import Bereston.Demo.Line_Prefix.JS.NodeModel

namespace Bereston.Demo.Line_Prefix.JS

open Bereston.Demo.Line_Prefix.JS.NodeModel

def prefixStep (acc : Bool × String) (c : Char) : Bool × String :=
  (c == '\n', (cond acc.1 (String.append acc.2 "> ") acc.2).push c)

def prefixChunk (atLineStart : Bool) (chunk : String) : Bool × String :=
  chunk.foldl prefixStep (atLineStart, "")

def transition (atLineStart : Bool) (event : ProgramEvent) : Action Bool Bool :=
  match event with
  | .data chunk => do
    let result := prefixChunk atLineStart chunk
    write result.2
    pure result.1
  | .inputClosed => do
    closeOutput
    pure atLineStart

def main : Action Bool Unit := do
  openUtf8Input "in.txt"
  openUtf8Output "out.txt"
  onEvent true transition

end Bereston.Demo.Line_Prefix.JS
