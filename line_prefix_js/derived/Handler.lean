namespace LinePrefixJS

def initial : Bool := true

def step (acc : Bool × String) (c : Char) : Bool × String :=
  (c == '\n', (cond acc.1 (String.append acc.2 "> ") acc.2).push c)

def handle (atLineStart : Bool) (chunk : String) : Bool × String :=
  chunk.foldl step (atLineStart, "")

end LinePrefixJS
