import ActionModel

namespace LinePrefixJS.PrefixProgram

open ActionModel

/-- Whether the next input character is at the start of a line. -/
abbrev State := Bool

def prefixChunk (atLineStart : Bool) (chunk : String) : Bool × String :=
  chunk.foldl (init := (atLineStart, "")) fun (startsLine, output) c =>
    let output := if startsLine then output ++ "> " else output
    (c == '\n', output.push c)

def transition (atLineStart : State) : ProgramEvent → Action State State
  | .data chunk => do
    let (at_line_start', text) := prefixChunk atLineStart chunk
    write text
    pure at_line_start'
  | .inputClosed => do
    closeOutput
    pure atLineStart

def main : Action State Unit := do
  openUtf8Input "in.txt"
  openUtf8Output "out.txt"
  onEvent true transition

end LinePrefixJS.PrefixProgram
