import UTF8_Spec

namespace Copier

open Bereston.UTF8

abbrev Text := List Char

/-- Encoding each complete scalar separately models a UTF-8 string write. -/
def encodeText (text : Text) : List UInt8 :=
  text.flatMap (fun c => (encoding c.val).getD [])

/-- A valid file is a complete UTF-8 encoding of some text, possibly empty. -/
def Valid (bytes : List UInt8) : Prop :=
  ∃ text : Text, encodes_text text bytes

end Copier
