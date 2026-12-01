import Utf8Laws

namespace LinePrefixJS

/-- An empty result submits no write. -/
def submitted (text : String) : List String :=
  if text.isEmpty then [] else [text]

/-- Replay the supplied handler over the deliveries and record the writes in order. -/
def writes (handle : Bool → String → Bool × String) (atStart : Bool) : List String → List String
  | [] => []
  | chunk :: more =>
    let (next, out) := handle atStart chunk
    submitted out ++ writes handle next more

/-- Replay the raw decoder calls, including its final emission. -/
def emissions (D : Decoder) (state : D.State) : List (List UInt8) → List String
  | [] => [D.decode_done state]
  | buffer :: more =>
    let (next, text) := D.decode_buffer state buffer
    text :: emissions D next more

/-- Encode a sequence of complete scalars per the UTF-8 writer contract. -/
def encodeText (text : String) : List UInt8 :=
  text.toList.flatMap fun c => (encoding c.val).getD []

inductive OutputEvent where
  | write (text : String)
  | close

/-- The input close event requests output close after all data deliveries. -/
def outputTrace (handle : Bool → String → Bool × String) (initial : Bool)
    (chunks : List String) : List OutputEvent :=
  (writes handle initial chunks).map OutputEvent.write ++ [.close]

end LinePrefixJS
