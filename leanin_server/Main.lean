import LeanIO.Backend.LeanIn

open LeanIO.Backend.LeanIn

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

private def prefixRequest : Handler := fun request response => do
  response.start {
    status := 200
    reason := "OK"
    headers := #[("Content-Type", "text/plain; charset=utf-8")]
  }

  let mut state : PrefixState := {}
  repeat
    let some chunk ← request.body.recv (64 * 1024) | break
    let (nextState, output) := prefixChunk state chunk
    if !output.isEmpty then response.write output
    state := nextState

  let (_, finalOutput) := prefixChunk state ByteArray.empty true
  if !finalOutput.isEmpty then response.write finalOutput
  response.finish

def main : IO UInt32 := do
  let router := NativeRouter.empty
    |>.route .post "/" prefixRequest
    |>.route .post "/{*path}" prefixRequest
  let hooks ← LeanIn.Runtime.Hooks.new
  let server ← serveWithHandle hooks (dispatch router.toTrie) 8000
  IO.println "Line prefix server listening on http://127.0.0.1:8000"
  (← IO.getStdout).flush
  match ← server.join with
  | .ok () => return 0
  | .error error =>
    IO.eprintln error
    return 1
