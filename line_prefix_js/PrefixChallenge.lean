/- Reviewed statements and definition types. The submission supplies the holes. -/
import PrefixModel
import PrefixLaws

namespace LinePrefixJS

instance decide_has_more_input (input : List Char) (pos : Position input) :
    Decidable (has_more_input input pos) := by sorry

instance decide_prefix_needed (input : List Char) (pos : Position input) :
    Decidable (prefix_needed input pos) := by sorry

def initial : Bool := by sorry

def handle (atLineStart : Bool) (chunk : String) : Bool × String := by sorry

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by sorry

theorem writes_correct (chunks : List String) :
    prefix_lines (String.join chunks) (String.join (writes handle initial chunks)) := by
  sorry

/-- At the output close request, the submitted text obeys the whole-text
    rule and the bytes of the submitted writes form its valid UTF-8 encoding. -/
theorem correct_at_close (D : Decoder) (node : node_characterization D)
    (bytes : List UInt8) (buffers : List (List UInt8)) (chunks : List String)
    (partition : buffers.flatten = bytes)
    (delivery : String.join chunks = String.join (emissions D D.start buffers)) :
    ∃ submittedWrites : List String,
      outputTrace handle initial chunks = submittedWrites.map OutputEvent.write ++ [.close] ∧
      (∃ decodedText : String, decodes_string bytes decodedText) ∧
      ∀ decodedText : String, decodes_string bytes decodedText →
        prefix_lines decodedText (String.join submittedWrites) ∧
        (submittedWrites.map encodeText).flatten = encodeText (String.join submittedWrites) ∧
        encodes_text (submittedWrites.map encodeText).flatten (String.join submittedWrites).toList := by
  sorry

end LinePrefixJS
