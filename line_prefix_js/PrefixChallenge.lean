/- Reviewed statements and definition types. The submission supplies the holes. -/
import PrefixModel
import TextSpec

namespace LinePrefixJS

instance decide_has_more_input (input : Text) (pos : Position input) :
    Decidable (has_more_input input pos) := by sorry

instance decide_prefix_needed (input : Text) (pos : Position input) :
    Decidable (prefix_needed input pos) := by sorry

def initial : Bool := by sorry

def handle (atLineStart : Bool) (chunk : String) : Bool × String := by sorry

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by sorry

theorem writes_correct (chunks : List String) :
    prefix_lines (chunks.map String.toList).flatten (writes handle initial chunks).flatten := by
  sorry

/-- At the output close request, the submitted text obeys the whole-text
    rule and the bytes of the submitted writes form its valid UTF-8 encoding. -/
theorem correct_at_close (D : Decoder) (node : node_characterization D)
    (bytes : List UInt8) (buffers : List (List UInt8)) (chunks : List String)
    (partition : buffers.flatten = bytes)
    (delivery : (chunks.map String.toList).flatten = (emissions D D.start buffers).flatten) :
    ∃ submittedWrites : List Text,
      outputTrace handle initial chunks = submittedWrites.map OutputEvent.write ++ [.close] ∧
      (∃ decodedText : Text, decodes bytes decodedText) ∧
      ∀ decodedText : Text, decodes bytes decodedText →
        prefix_lines decodedText submittedWrites.flatten ∧
        (submittedWrites.map encodeText).flatten = encodeText submittedWrites.flatten ∧
        encodes_text (submittedWrites.map encodeText).flatten submittedWrites.flatten := by
  sorry

end LinePrefixJS
