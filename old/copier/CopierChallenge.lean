import StreamModel

set_option warn.sorry false

namespace Copier

open Bereston.UTF8

theorem valid_roundtrip {bytes : Bytes} {text : Text}
    (hv : Valid bytes) (hd : decodes bytes text) : encodeText text = bytes := by sorry

theorem textEvents_scalar (D : UTF8_Streaming_Decoder) (bs : List Bytes) (s : D.State) :
    ∀ t ∈ textEvents D bs s, ∀ c ∈ t, is_unicode_scalar c.val = true := by sorry

theorem good_copy {D : UTF8_Streaming_Decoder}
    (hnode : node_v26_utf8_streaming_decoder D)
    {bytes : Bytes} (hv : Valid bytes) {bs : List Bytes}
    (hp : Partition bytes bs) (e : Execution (initial D good bs)) :
    ∃ i, (e.state i).done = true ∧ (e.state i).output = bytes := by sorry

theorem executions_exist (D : UTF8_Streaming_Decoder) (p : Program) (bs : List Bytes) :
    Nonempty (Execution (initial D p bs)) := by sorry

theorem bad_counterexample {D : UTF8_Streaming_Decoder}
    (hnode : node_v26_utf8_streaming_decoder D) :
    Valid witnessBytes ∧ Partition witnessBytes witnessBuffers ∧
    toString D (.buffer [0xC2]) = [replacement_char] ∧
    toString D (.buffer [0xA9]) = [replacement_char] ∧
    ∃ e : Execution (initial D bad witnessBuffers), ∃ i,
      (e.state i).done = true ∧ (e.state i).output = witnessOutput ∧
      (e.state i).output ≠ witnessBytes := by sorry

end Copier
