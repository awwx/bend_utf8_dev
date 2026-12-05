import LeanIO

open Std Async Http
open LeanIO.Router

private structure PrefixState where
  atLineStart : Bool := true
  pending : ByteArray := ByteArray.empty

/-- The length and allowed second-byte range of a sequence with this lead byte. -/
private def utf8Bounds (lead : UInt8) : Nat × UInt8 × UInt8 :=
  if 0xC2 ≤ lead && lead ≤ 0xDF then (2, 0x80, 0xBF)
  else if lead == 0xE0 then (3, 0xA0, 0xBF)
  else if lead == 0xED then (3, 0x80, 0x9F)
  else if 0xE0 ≤ lead && lead ≤ 0xEF then (3, 0x80, 0xBF)
  else if lead == 0xF0 then (4, 0x90, 0xBF)
  else if lead == 0xF4 then (4, 0x80, 0x8F)
  else if 0xF1 ≤ lead && lead ≤ 0xF3 then (4, 0x80, 0xBF)
  else (0, 0x80, 0xBF)

private def prefixChunk (state : PrefixState) (input : ByteArray) (atEnd : Bool := false) :
    PrefixState × ByteArray := Id.run do
  let bytes := if state.pending.isEmpty then input else state.pending ++ input
  let mut atLineStart := state.atLineStart
  let mut output := ByteArray.empty
  let mut pos := 0
  while pos < bytes.size do
    let lead := bytes[pos]!
    if lead < 0x80 then
      if atLineStart then output := output ++ "> ".toUTF8
      output := output.push lead
      atLineStart := lead == 0x0A
      pos := pos + 1
    else
      let (width, secondMin, secondMax) := utf8Bounds lead
      let mut size := 1
      while size < width && pos + size < bytes.size do
        let next := bytes[pos + size]!
        let low := if size == 1 then secondMin else 0x80
        let high := if size == 1 then secondMax else 0xBF
        if next < low || high < next then break
        size := size + 1
      -- Save a valid but incomplete suffix for the next request chunk.
      if size < width && pos + size == bytes.size && !atEnd then
        return (⟨atLineStart, bytes.extract pos bytes.size⟩, output)
      if atLineStart then output := output ++ "> ".toUTF8
      if size == width then
        output := bytes.copySlice pos output output.size size false
      else
        -- Replace the maximal valid prefix of an ill-formed sequence.
        output := output ++ "�".toUTF8
      atLineStart := false
      pos := pos + size
  return ({ atLineStart }, output)

private def prefixRequest : HandlerFn := fun request => do
  -- Std.Http drains unread request data once the response starts.
  let mut state : PrefixState := {}
  let mut result := ByteArray.empty
  for chunk in request.body do
    let (nextState, output) := prefixChunk state chunk.data
    result := result ++ output
    state := nextState
  let (_, finalOutput) := prefixChunk state ByteArray.empty true
  let body ← Body.Full.ofByteArray (result ++ finalOutput)
  return Response.ok.header! "content-type" "text/plain; charset=utf-8" |>.body
    (Body.Any.ofBody body)

def main : IO Unit := Async.block do
  let router := Router.empty
    |>.addRoute (Route.new .post "/" prefixRequest)
    |>.addRoute (Route.new .post "/{*path}" prefixRequest)
  let address : Net.SocketAddress := .v4 ⟨.ofParts 0 0 0 0, 8000⟩
  let server ← router.serve address
  IO.println "Line prefix server listening on port 8000"
  (← IO.getStdout).flush
  server.waitShutdown
