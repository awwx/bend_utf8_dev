/- Trusted challenge: the solution supplies the decoder and its correctness
proof. Review this file alongside Utf8Laws.lean and comparator.json. -/
import Utf8Laws

set_option warn.sorry false

namespace Utf8Pure

def decoder : UTF8_Streaming_Decoder := by sorry

theorem decoder_correct : perfect_utf8_streaming_decoder decoder := by sorry

end Utf8Pure
