import LeanIO.Backend.LeanIn
import derived.Utf8Decoder

open LeanIO.Backend.LeanIn

private def prefixChunk (atLineStart : Bool) (text : String) : Bool × String :=
  text.foldl (fun (lineStart, output) c =>
    (c == '\n', (if lineStart then output ++ "> " else output).push c)) (atLineStart, "")

private def prefixRequest : Handler := fun request response => do
  response.start {
    status := 200
    reason := "OK"
    headers := #[("Content-Type", "text/plain; charset=utf-8")]
  }

  let decoder := Utf8Pure.decoder
  let mut decoderState := decoder.start_state
  let mut atLineStart := true
  repeat
    let some chunk ← request.body.recv (64 * 1024) | break
    let (text, nextDecoderState) := decoder.decode_buffer decoderState chunk
    let (nextAtLineStart, output) := prefixChunk atLineStart text
    if !output.isEmpty then response.write output.toUTF8
    decoderState := nextDecoderState
    atLineStart := nextAtLineStart

  let (_, finalOutput) := prefixChunk atLineStart (decoder.decode_done decoderState)
  if !finalOutput.isEmpty then response.write finalOutput.toUTF8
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
