/- Trusted challenge: the solution supplies the decoder and its correctness
proof. Review this file alongside Bereston/UTF8/Spec.lean and
comparator/utf8-impl.json. -/
import Bereston.UTF8.Spec

set_option warn.sorry false

namespace Bereston.Demo.UTF8.Impl

open Bereston.UTF8.Spec

def decoder : UTF8_Streaming_Decoder := by sorry

theorem decoder_correct : decoder.perfect := by sorry

end Bereston.Demo.UTF8.Impl
