import Bereston.UTF8.Spec.derived.Solution

namespace Bereston.Demo.UTF8.Impl

open Bereston.UTF8.Spec

/-- The shortest-form encoding as `Nat` arithmetic on `n = cp.toNat`
(meaningful for `n < 0x200000`). -/
def enc32 (cp : UInt32) : List UInt8 :=
  let n := cp.toNat
  if n < 0x80 then [UInt8.ofNat n]
  else if n < 0x800 then [UInt8.ofNat (0xC0 + n / 64), UInt8.ofNat (0x80 + n % 64)]
  else if n < 0x10000 then
    [UInt8.ofNat (0xE0 + n / 4096), UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]
  else
    [UInt8.ofNat (0xF0 + n / 262144), UInt8.ofNat (0x80 + n / 4096 % 64),
     UInt8.ofNat (0x80 + n / 64 % 64), UInt8.ofNat (0x80 + n % 64)]

theorem encoding_eq (cp : UInt32) :
    encoding cp = if cp.toNat < 0x200000 then some (enc32 cp) else none := by
  unfold encoding
  rw [SpecCheck.one_shape, SpecCheck.two_shape,
    SpecCheck.three_shape, SpecCheck.four_shape]
  by_cases h1 : cp.toNat < 0x80
  · have : cp.toNat < 0x200000 := by omega
    simp [h1, this, enc32, Option.orElse]
  by_cases h2 : cp.toNat < 0x800
  · have : cp.toNat < 0x200000 := by omega
    simp [h1, h2, this, enc32, Option.orElse]
  by_cases h3 : cp.toNat < 0x10000
  · have : cp.toNat < 0x200000 := by omega
    simp [h1, h2, h3, this, enc32, Option.orElse]
  by_cases h4 : cp.toNat < 0x200000
  · simp [h1, h2, h3, h4, enc32, Option.orElse]
  · simp [h1, h2, h3, h4, Option.orElse]

end Bereston.Demo.UTF8.Impl
