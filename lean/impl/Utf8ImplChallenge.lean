/- Trusted challenge: the solution supplies the decoder and its correctness
proof. Review this file alongside UTF8_Spec.lean and comparator.json. -/
import UTF8_Spec

set_option warn.sorry false

namespace Utf8Pure

open Bereston.UTF8

def decoder : UTF8_Streaming_Decoder := by sorry

theorem decoder_correct : decoder.perfect := by sorry

end Utf8Pure
