/- Reviewed statements and definition types. The submission supplies the holes. -/
import NodeModel
import PrefixLaws

namespace LinePrefixJS

open Bereston.UTF8

open NodeModel

instance decide_has_more_input (input : List Char) (pos : Position input) :
    Decidable (has_more_input input pos) := by sorry

instance decide_prefix_needed (input : List Char) (pos : Position input) :
    Decidable (prefix_needed input pos) := by sorry

def main : Action Bool Unit := by sorry

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by sorry

/-- Once the run has requested close, all input was delivered and the ordered
    submissions through that request are the required output. -/
theorem correct_at_close (D : UTF8_Streaming_Decoder)
    (node : node_v26_utf8_streaming_decoder D)
    (bytes : List UInt8) (buffers : List ByteArray) (chunks : List String)
    (partition : (buffers.map ByteArray.toList).flatten = bytes)
    (delivery : String.join chunks = String.join (emissions D D.start_state buffers))
    (script : List Step) (runtime : Runtime Bool) (run : NodeModel.run main chunks script = .ok runtime)
    (requested : .close ∈ submissions runtime.trace) :
    runtime.inputPhase = .closed ∧ runtime.remainingInput = [] ∧
    ∃ writes : List String,
      submissions runtime.trace = writes.map OutputOperation.write ++ [.close] ∧
      (∃ decodedText : String, decodes_utf8 bytes decodedText) ∧
      ∀ decodedText : String, decodes_utf8 bytes decodedText →
        prefix_lines decodedText (String.join writes) ∧
        (writes.map encodeText).flatten = encodeText (String.join writes) ∧
        encodes_text (String.join writes).toList (writes.map encodeText).flatten := by sorry

/-- At exit the output has closed and all submitted writes have completed in order. -/
theorem correct_at_exit (D : UTF8_Streaming_Decoder)
    (node : node_v26_utf8_streaming_decoder D)
    (bytes : List UInt8) (buffers : List ByteArray) (chunks : List String)
    (partition : (buffers.map ByteArray.toList).flatten = bytes)
    (delivery : String.join chunks = String.join (emissions D D.start_state buffers))
    (script : List Step) (runtime : Runtime Bool) (run : NodeModel.run main chunks script = .ok runtime)
    (idle : runtime.hasOutstandingWork = false) :
    runtime.outputPhase = .closed ∧
    submissions runtime.trace = runtime.completedWrites.map OutputOperation.write ++ [.close] ∧
    (∃ decodedText : String, decodes_utf8 bytes decodedText) ∧
    ∀ decodedText : String, decodes_utf8 bytes decodedText →
      prefix_lines decodedText runtime.output ∧
      (runtime.completedWrites.map encodeText).flatten = encodeText runtime.output ∧
      encodes_text runtime.output.toList (runtime.completedWrites.map encodeText).flatten := by sorry

/-- Every valid finite execution prefix can be extended to a finished run. -/
theorem can_finish (chunks : List String) (script : List Step) (runtime : Runtime Bool)
    (run : NodeModel.run main chunks script = .ok runtime) :
    ∃ suffix final, runFrom runtime suffix = .ok final ∧ final.hasOutstandingWork = false := by sorry

end LinePrefixJS
