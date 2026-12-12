/- Specification cross-checks. This module imports only the specification.
Arithmetic lemmas below expose the values of the specified bit patterns;
no decoder or executable sequence classifier is used. -/
import Bereston.UTF8.Spec

set_option doc.verso false

namespace Bereston.UTF8.Spec

namespace SpecCheck

theorem toByteArray_toList (bytes : List UInt8) :
    bytes.toByteArray.toList = bytes := by
  simpa [ByteArray.toList] using loop bytes 0 []
where
  loop (bytes : List UInt8) (i : Nat) (acc : List UInt8) :
      ByteArray.toList.loop bytes.toByteArray i acc = acc.reverse ++ bytes.drop i := by
    rw [ByteArray.toList.loop.eq_def]
    split
    · rename_i h
      have hi : i < bytes.length := by simpa using h
      rw [loop bytes (i + 1)]
      simp [ByteArray.get!, List.getElem?_eq_getElem hi, List.append_assoc]
    · rename_i h
      have hi : bytes.length ≤ i := by simpa using h
      simp [List.drop_eq_nil_of_le hi]
  termination_by bytes.length - i

/-- Running `feed` on a nonempty list decodes its first buffer before the rest. -/
theorem feed_cons (D : UTF8_Streaming_Decoder) (buffer : ByteArray) (rest : List ByteArray) (s : D.State) :
    (feed D (buffer :: rest)).run s =
      let (text, next) := D.decode_buffer s buffer
      let (more, finalState) := (feed D rest).run next
      (text ++ more, finalState) := by
  have run_buffer : (D.feed_buffer buffer).run s = D.decode_buffer s buffer := rfl
  simp only [feed, List.mapM_cons, StateT.run_bind, StateT.run_pure, run_buffer]
  cases h : D.decode_buffer s buffer with
  | mk text next =>
    simp only [h]
    change (let (texts, finalState) := (rest.mapM D.feed_buffer).run next
      (String.join (text :: texts), finalState)) = _
    simp only [String.join_cons]
    cases (rest.mapM D.feed_buffer).run next
    rfl

/-- Feeding appended buffers resumes from the state left by the first list. -/
theorem feed_append (D : UTF8_Streaming_Decoder)
    (buffers rest : List ByteArray) (s : D.State) :
    (feed D (buffers ++ rest)).run s =
      let (text, next) := (feed D buffers).run s
      let (more, finalState) := (feed D rest).run next
      (text ++ more, finalState) := by
  induction buffers generalizing s with
  | nil =>
    change (feed D rest).run s =
      (let (more, finalState) := (feed D rest).run s
       ("" ++ more, finalState))
    cases (feed D rest).run s
    simp only [String.empty_append]
  | cons buffer buffers ih =>
    rw [List.cons_append, feed_cons, feed_cons]
    cases D.decode_buffer s buffer with
    | mk text next =>
      dsimp only
      rw [ih]
      cases (feed D buffers).run next with
      | mk more state =>
        dsimp only
        cases (feed D rest).run state
        simp only [String.append_assoc]

/-! # Arithmetic facts about the specified byte shapes -/

/-- The value of eight Boolean bits, listed most significant first. -/
theorem bit8_toNat (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) :
    (BitVec.ofBoolListBE [b7, b6, b5, b4, b3, b2, b1, b0]).toNat =
      b7.toNat * 128 + b6.toNat * 64 + b5.toNat * 32 + b4.toNat * 16 +
      b3.toNat * 8 + b2.toNat * 4 + b1.toNat * 2 + b0.toNat := by
  revert b7 b6 b5 b4 b3 b2 b1 b0; decide

/-- A bit as `0`/`1`. -/
theorem testBit_toNat (n i : Nat) : (n.testBit i).toNat = n / 2 ^ i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

/-- The low `k` bits of `n`, summed with their weights (`lowBits_eq`). -/
def lowBits (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => lowBits n k + n / 2 ^ k % 2 * 2 ^ k

theorem lowBits_eq (n k : Nat) : lowBits n k = n % 2 ^ k := by
  induction k with
  | zero => simp [lowBits, Nat.mod_one]
  | succ k ih => rw [lowBits, ih, Nat.mod_pow_succ, Nat.mul_comm]

/-- Bits at or above `k` of a number below `2 ^ k` are clear. -/
theorem testBit_high {n k : Nat} (h : n < 2 ^ k) (i : Nat) (hi : k ≤ i) : n.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

/-- A 32-bit number whose bits `k .. 31` are clear is below `2 ^ k`. -/
theorem lt_of_testBit {n : Nat} (k : Nat) (hn : n < 2 ^ 32)
    (h : ∀ i, k ≤ i → i < 32 → n.testBit i = false) : n < 2 ^ k :=
  Nat.lt_pow_two_of_testBit n fun i hi =>
    if h32 : i < 32 then h i hi h32 else testBit_high hn i (by omega)

/-- From the shape's high zero bits (hypotheses `n.testBit i = false`, `k ≤ i < 32`)
to `n < 2 ^ k`, one candidate bit position at a time. -/
macro "high_bits_clear" : tactic => `(tactic| (
  intro i hk hi
  repeat (rcases Nat.eq_or_lt_of_le hk with e | hk; · subst e; assumption)
  omega))

private theorem boolZero_toNat : (@OfNat.ofNat Bool 0 boolOfNatZero).toNat = 0 := rfl
private theorem boolOne_toNat : (@OfNat.ofNat Bool 1 boolOfNatOne).toNat = 1 := rfl

/-- `byte_value cp k b` proves a byte-value goal `UInt8.ofNat e = byte ...`
whose free bits are bits `k .. k+b-1` of `cp.toNat`: it puts in context only
`lowBits (cp.toNat / 2 ^ k) b = cp.toNat / 2 ^ k % 2 ^ b`, so `omega` sees at
most eight bit atoms. -/
macro "byte_value" cp:term:max k:num b:num : tactic => `(tactic| (
  rw [← UInt8.toNat_inj]
  have hl := lowBits_eq (($cp).toNat / 2 ^ $k) $b
  simp only [lowBits, Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceMul] at hl
  simp only [byte, UInt8.toNat_ofBitVec, bit8_toNat, testBit_toNat, UInt8.toNat_ofNat', Nat.reducePow,
    boolZero_toNat, boolOne_toNat]
  omega))

private theorem getLsbD_eq_testBit (cp : UInt32) (i : Nat) :
    cp.toBitVec.getLsbD i = cp.toNat.testBit i := rfl

/-- Expand the 32 input bits into individual tests on the code point. -/
macro "expand_input_bits" : tactic => `(tactic| (
  simp only [codepoint_bits, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceMul, Nat.reduceAdd, BitVec.getMsbD, getLsbD_eq_testBit, Nat.reduceLT, Nat.reduceSub,
    decide_true, Bool.true_and]))

theorem one_shape (cp : UInt32) :
    one_byte_shape cp = if cp.toNat < 0x80 then some [UInt8.ofNat cp.toNat] else none := by
  unfold one_byte_shape
  expand_input_bits
  split
  · rename_i heq
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨⟨h31, h30, h29, h28, h27, h26, h25, h24⟩,
      ⟨h23, h22, h21, h20, h19, h18, h17, h16⟩,
      ⟨h15, h14, h13, h12, h11, h10, h9, h8⟩,
      ⟨h7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ := heq
    have h : cp.toNat < 0x80 := lt_of_testBit 7 cp.toNat_lt (by high_bits_clear)
    simp only [h, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    byte_value cp 0 7
  · rename_i hne
    have h : ¬ cp.toNat < 0x80 := fun h => hne _ _ _ _ _ _ _ (by
      simp only [testBit_high (k := 7) h, Nat.reduceLeDiff]; rfl)
    simp only [h, ↓reduceIte]

theorem two_shape (cp : UInt32) :
    two_byte_shape cp = if cp.toNat < 0x800 then some [UInt8.ofNat (0xC0 + cp.toNat / 64), UInt8.ofNat (0x80 + cp.toNat % 64)] else none := by
  unfold two_byte_shape
  expand_input_bits
  split
  · rename_i heq
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨⟨h31, h30, h29, h28, h27, h26, h25, h24⟩,
      ⟨h23, h22, h21, h20, h19, h18, h17, h16⟩,
      ⟨h15, h14, h13, h12, h11, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ := heq
    have h : cp.toNat < 0x800 := lt_of_testBit 11 cp.toNat_lt (by high_bits_clear)
    simp only [h, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨by byte_value cp 6 5, by byte_value cp 0 6⟩
  · rename_i hne
    have h : ¬ cp.toNat < 0x800 := fun h => hne _ _ _ _ _ _ _ _ _ _ _ (by
      simp only [testBit_high (k := 11) h, Nat.reduceLeDiff]; rfl)
    simp only [h, ↓reduceIte]

theorem three_shape (cp : UInt32) :
    three_byte_shape cp = if cp.toNat < 0x10000 then some [UInt8.ofNat (0xE0 + cp.toNat / 4096), UInt8.ofNat (0x80 + cp.toNat / 64 % 64),
      UInt8.ofNat (0x80 + cp.toNat % 64)] else none := by
  unfold three_byte_shape
  expand_input_bits
  split
  · rename_i heq
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨⟨h31, h30, h29, h28, h27, h26, h25, h24⟩,
      ⟨h23, h22, h21, h20, h19, h18, h17, h16⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ := heq
    have h : cp.toNat < 0x10000 := lt_of_testBit 16 cp.toNat_lt (by high_bits_clear)
    simp only [h, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨by byte_value cp 12 4, by byte_value cp 6 6, by byte_value cp 0 6⟩
  · rename_i hne
    have h : ¬ cp.toNat < 0x10000 := fun h => hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by
      simp only [testBit_high (k := 16) h, Nat.reduceLeDiff]; rfl)
    simp only [h, ↓reduceIte]

theorem four_shape (cp : UInt32) :
    four_byte_shape cp = if cp.toNat < 0x200000 then some [UInt8.ofNat (0xF0 + cp.toNat / 262144), UInt8.ofNat (0x80 + cp.toNat / 4096 % 64),
      UInt8.ofNat (0x80 + cp.toNat / 64 % 64), UInt8.ofNat (0x80 + cp.toNat % 64)] else none := by
  unfold four_byte_shape
  expand_input_bits
  split
  · rename_i heq
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨⟨h31, h30, h29, h28, h27, h26, h25, h24⟩,
      ⟨h23, h22, h21, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ := heq
    have h : cp.toNat < 0x200000 := lt_of_testBit 21 cp.toNat_lt (by high_bits_clear)
    simp only [h, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
    exact ⟨by byte_value cp 18 3, by byte_value cp 12 6, by byte_value cp 6 6, by byte_value cp 0 6⟩
  · rename_i hne
    have h : ¬ cp.toNat < 0x200000 := fun h => hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by
      simp only [testBit_high (k := 21) h, Nat.reduceLeDiff]; rfl)
    simp only [h, ↓reduceIte]


-- The four possible encodings, with their shortest-form bounds.
theorem encoding_cases (cp : UInt32) (seq : List UInt8) (h : encoding cp = some seq) :
    (cp.toNat < 128 ∧ seq = [UInt8.ofNat cp.toNat]) ∨
    (128 ≤ cp.toNat ∧ cp.toNat < 2048 ∧ seq = [UInt8.ofNat (192 + cp.toNat / 64), UInt8.ofNat (128 + cp.toNat % 64)]) ∨
    (2048 ≤ cp.toNat ∧ cp.toNat < 65536 ∧ seq = [UInt8.ofNat (224 + cp.toNat / 4096), UInt8.ofNat (128 + cp.toNat / 64 % 64), UInt8.ofNat (128 + cp.toNat % 64)]) ∨
    (65536 ≤ cp.toNat ∧ cp.toNat < 2097152 ∧ seq = [UInt8.ofNat (240 + cp.toNat / 262144), UInt8.ofNat (128 + cp.toNat / 4096 % 64), UInt8.ofNat (128 + cp.toNat / 64 % 64), UInt8.ofNat (128 + cp.toNat % 64)]) := by
  unfold encoding at h
  rw [one_shape, two_shape, three_shape, four_shape] at h
  simp only [Option.orElse_eq_orElse, Option.orElse] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all

theorem encoding_front (a b : UInt32) (s t r u : List UInt8)
    (ha : encoding a = some s) (hb : encoding b = some t)
    (he : s ++ r = t ++ u) : a = b ∧ s = t := by
  have h := encoding_cases a s ha
  have k := encoding_cases b t hb
  rcases h with ⟨h, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩ <;>
    rcases k with ⟨k, rfl⟩ | ⟨k, kk, rfl⟩ | ⟨k, kk, rfl⟩ | ⟨k, kk, rfl⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at he <;>
    simp only [← UInt8.toNat_inj, UInt8.toNat_ofNat'] at he
  all_goals
    have hab : a = b := by
      apply UInt32.toNat_inj.mp
      omega
    subst b
    exact ⟨rfl, Option.some.inj (ha.symm.trans hb)⟩

end SpecCheck

/-! # Specification checks and uniqueness of encoding prefixes -/

theorem is_surrogate_code_point_examples_proved : is_surrogate_code_point_examples := by
  unfold is_surrogate_code_point_examples; decide

theorem begins_with_encoding_of_scalar_unique_proved :
    begins_with_encoding_of_scalar_unique := by
  rintro buffer ⟨cp1, r1⟩ ⟨s1, e1, h1⟩ ⟨cp2, r2⟩ ⟨s2, e2, h2⟩
  obtain ⟨rfl, rfl⟩ := SpecCheck.encoding_front cp1 cp2 s1 s2 r1 r2 e1.2 e2.2 (h1.trans h2.symm)
  have hrest : r1 = r2 := List.append_cancel_left (h1.trans h2.symm)
  rw [hrest]

theorem not_incomplete_sequence_extended_proved : not_incomplete_sequence_extended := by
  intro b more extra h ⟨_, rest, hrest, hr⟩
  apply h
  refine ⟨by simp, extra ++ rest, ?_, by simpa [List.append_assoc] using hr⟩
  exact fun he => hrest (List.append_eq_nil_iff.mp he).2

private theorem maximal_subpart_is_prefix {b1 : UInt8} {more s : List UInt8}
    (h : is_maximal_subpart s (b1 :: more)) : is_prefix s (b1 :: more) := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, hp, _, _⟩
  · exact ⟨more, rfl⟩
  · exact hp

private theorem maximal_subpart_excludes_valid_sequence
    {b1 : UInt8} {more s : List UInt8} (h : is_maximal_subpart s (b1 :: more)) :
    ¬ begins_with_valid_sequence (b1 :: more) := by
  rcases h with h | h
  · exact h.1
  · exact h.1

private theorem maximal_subpart_nonempty {b1 : UInt8} {more s : List UInt8}
    (h : is_maximal_subpart s (b1 :: more)) : s ≠ [] := by
  intro hs
  subst s
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h, _⟩
  · cases h
  · exact h.1 rfl

theorem maximal_subpart_lt (b1 : UInt8) (more s : List UInt8) (x : UInt8) (e : List UInt8)
    (h1 : is_maximal_subpart s (b1 :: more))
    (h2 : is_maximal_subpart (s ++ x :: e) (b1 :: more)) : False := by
  rcases h2 with ⟨_, _, he⟩ | ⟨_, hp, hv, _⟩
  · have hlen := congrArg List.length he
    have hpos := List.length_pos_iff.mpr (maximal_subpart_nonempty h1)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  · rcases h1 with ⟨_, hn, rfl⟩ | ⟨_, _, _, hmax⟩
    · exact not_incomplete_sequence_extended_proved b1 [] (x :: e) hn hv
    · exact hmax x e hp hv

private theorem maximal_subparts_eq {b1 : UInt8} {more s1 s2 : List UInt8}
    (h1 : is_maximal_subpart s1 (b1 :: more))
    (h2 : is_maximal_subpart s2 (b1 :: more)) : s1 = s2 := by
  obtain ⟨t1, ht1⟩ := maximal_subpart_is_prefix h1
  obtain ⟨t2, ht2⟩ := maximal_subpart_is_prefix h2
  rcases List.append_eq_append_iff.mp (ht1.trans ht2.symm) with ⟨a, hs, _⟩ | ⟨c, hs, _⟩
  · cases a with
    | nil => simpa using hs.symm
    | cons x e => subst hs; exact (maximal_subpart_lt b1 more s1 x e h1 h2).elim
  · cases c with
    | nil => simpa using hs
    | cons x e => subst hs; exact (maximal_subpart_lt b1 more s2 x e h2 h1).elim


/-! # Existence: a longest eligible prefix in a finite buffer -/

private theorem bounded_max (P : Nat → Prop) (bound : Nat)
    (hne : ∃ n, n ≤ bound ∧ P n) :
    ∃ n, n ≤ bound ∧ P n ∧ ∀ m, m ≤ bound → P m → m ≤ n := by
  classical
  induction bound with
  | zero =>
    obtain ⟨n, hn, hp⟩ := hne
    have : n = 0 := by omega
    subst n
    exact ⟨0, by omega, hp, by omega⟩
  | succ bound ih =>
    by_cases h : P (bound + 1)
    · exact ⟨bound + 1, by omega, h, by omega⟩
    · have small : ∃ n, n ≤ bound ∧ P n := by
        obtain ⟨n, hn, hp⟩ := hne
        have hnsmall : n ≤ bound := by
          by_cases hh : n ≤ bound
          · exact hh
          · have : n = bound + 1 := by omega
            subst n
            exact (h hp).elim
        exact ⟨n, hnsmall, hp⟩
      obtain ⟨n, hn, hp, hm⟩ := ih small
      refine ⟨n, by omega, hp, ?_⟩
      intro m hmb hmp
      apply hm m _ hmp
      by_cases hh : m ≤ bound
      · exact hh
      · have : m = bound + 1 := by omega
        subst m
        exact (h hmp).elim

theorem exactly_one_maximal_subpart_proved :
    exactly_one_maximal_subpart := by
  classical
  intro buffer ⟨h_nonempty, hn⟩
  obtain ⟨b, more, rfl⟩ := List.exists_cons_of_ne_nil h_nonempty
  suffices ∃ s, is_maximal_subpart s (b :: more) by
    obtain ⟨s, hs⟩ := this
    exact ExistsUnique.intro s hs (fun _ h => maximal_subparts_eq h hs)
  by_cases hb : is_incomplete_sequence [b]
  · let P := fun n => ∃ s : List UInt8, s.length = n ∧ is_prefix s (b :: more) ∧
      is_incomplete_sequence s
    have hne : ∃ n, n ≤ (b :: more).length ∧ P n :=
      ⟨1, by simp, [b], rfl, ⟨more, rfl⟩, hb⟩
    obtain ⟨n, _, ⟨s, hs, hp, hv⟩, hm⟩ := bounded_max P (b :: more).length hne
    refine ⟨s, Or.inr ⟨hn, hp, hv, ?_⟩⟩
    intro c extra
    dsimp only
    intro he hevalid
    obtain ⟨r, hr⟩ := he
    have hl := congrArg List.length hr
    simp only [List.length_append, List.length_cons] at hl
    have := hm (s ++ c :: extra).length (by simp; omega)
      ⟨s ++ c :: extra, rfl, ⟨r, hr⟩, hevalid⟩
    simp only [List.length_append, List.length_cons] at this
    omega
  · exact ⟨[b], Or.inl ⟨hn, hb, rfl⟩⟩

theorem is_unicode_scalar_matches_char_proved : is_unicode_scalar_matches_char := by
  intro cp
  simp only [is_unicode_scalar, is_surrogate_code_point, UInt32.isValidChar,
    Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not, ge_iff_le,
    UInt32.le_iff_toNat_le, UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem encoding_nonempty (cp : UInt32) (s : List UInt8)
    (h : encoding cp = some s) : s ≠ [] := by
  have := SpecCheck.encoding_cases cp s h
  rcases this with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

private theorem decodes_first_character_nil (output : Char × List UInt8) :
    ¬ decodes_first_character [] output := by
  rintro (⟨c, rest, ⟨seq, henc, hseq⟩, _⟩ | ⟨s, rest, hmax, hbuf, _⟩)
  · exact encoding_nonempty c.val seq henc.2 (List.append_eq_nil_iff.mp hseq).1
  · have hs := (List.append_eq_nil_iff.mp hbuf).1
    subst s
    rcases hmax with h | ⟨_, _, h, _⟩
    · exact h
    · exact h.1 rfl

theorem decodes_first_nil_none : decodes_first [] none :=
  Or.inl ⟨fun ⟨output, h⟩ => decodes_first_character_nil output h, rfl⟩

theorem decodes_first_some_iff {buffer : List UInt8} {output : Char × List UInt8} :
    decodes_first buffer (some output) ↔ decodes_first_character buffer output := by
  constructor
  · rintro (⟨_, h⟩ | ⟨candidate, h, he⟩)
    · cases h
    · cases he
      exact h
  · intro h
    exact Or.inr ⟨output, h, rfl⟩

private theorem decodes_first_results_eq {bytes : List UInt8}
    {r1 r2 : Option (Char × List UInt8)} (h1 : decodes_first bytes r1)
    (h2 : decodes_first bytes r2) : r1 = r2 := by
  rcases h1 with ⟨hn1, rfl⟩ | ⟨o1, h1, rfl⟩ <;>
    rcases h2 with ⟨hn2, rfl⟩ | ⟨o2, h2, rfl⟩
  · rfl
  · exact (hn1 ⟨o2, h2⟩).elim
  · exact (hn2 ⟨o1, h1⟩).elim
  · cases bytes with
    | nil => exact (decodes_first_character_nil o1 h1).elim
    | cons b1 more =>
      rcases h1 with ⟨cp1, rest1, hb1, rfl⟩ | ⟨s1, rest1, hs1, he1, rfl⟩ <;>
      rcases h2 with ⟨cp2, rest2, hb2, rfl⟩ | ⟨s2, rest2, hs2, he2, rfl⟩
      · have h : (cp1.val, rest1) = (cp2.val, rest2) :=
          begins_with_encoding_of_scalar_unique_proved (b1 :: more) hb1 hb2
        obtain ⟨hc, rfl⟩ := Prod.mk.inj h
        rw [Char.ext hc]
      · exact (maximal_subpart_excludes_valid_sequence hs2 ⟨_, _, hb1⟩).elim
      · exact (maximal_subpart_excludes_valid_sequence hs1 ⟨_, _, hb2⟩).elim
      · have h := exactly_one_maximal_subpart_proved (b1 :: more)
          ⟨by simp, maximal_subpart_excludes_valid_sequence hs1⟩
        have hs := h.unique hs1 hs2
        subst hs
        rw [List.append_cancel_left (he1.trans he2.symm)]

private theorem decodes_first_output_exists (b : UInt8) (more : List UInt8) :
    ∃ output, decodes_first_character (b :: more) output := by
  classical
  by_cases h : begins_with_valid_sequence (b :: more)
  · obtain ⟨cp, rest, seq, he, hs⟩ := h
    let c : Char := ⟨cp, (is_unicode_scalar_matches_char_proved cp).mp he.1⟩
    exact ⟨(c, rest), Or.inl ⟨c, rest, ⟨seq, he, hs⟩, rfl⟩⟩
  · obtain ⟨s, hs⟩ :=
      (exactly_one_maximal_subpart_proved (b :: more) ⟨by simp, h⟩).exists
    obtain ⟨rest, hr⟩ := maximal_subpart_is_prefix hs
    exact ⟨(replacement_char, rest), Or.inr ⟨s, rest, hs, hr, rfl⟩⟩

theorem exactly_one_first_decoding_proved : exactly_one_first_decoding := by
  intro bytes
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ => decodes_first_results_eq)
  cases bytes with
  | nil => exact ⟨none, decodes_first_nil_none⟩
  | cons b more =>
    obtain ⟨output, h⟩ := decodes_first_output_exists b more
    exact ⟨some output, decodes_first_some_iff.mpr h⟩

theorem decodes_first_none_iff_empty_proved :
    decodes_first_none_iff_empty := by
  intro buffer result h
  cases buffer with
  | nil =>
    exact ⟨fun _ => rfl, fun _ =>
      (exactly_one_first_decoding_proved []).unique h decodes_first_nil_none⟩
  | cons b more =>
    constructor
    · intro hr
      subst result
      rcases h with ⟨hn, _⟩ | ⟨output, _, hs⟩
      · exact (hn (decodes_first_output_exists b more)).elim
      · cases hs
    · intro h
      cases h

private theorem first_progress (bytes : List UInt8) (cp : Char) (rest : List UInt8)
    (h : decodes_first bytes (some (cp, rest))) : rest.length < bytes.length := by
  have h := decodes_first_some_iff.mp h
  cases bytes with
  | nil => exact (decodes_first_character_nil (cp, rest) h).elim
  | cons b more =>
    rcases h with ⟨c, r, ⟨s, he, hs⟩, hr⟩ | ⟨s, r, hmax, hs, hr⟩
    · cases hr
      have hn := encoding_nonempty cp.val s he.2
      have hl := congrArg List.length hs
      have : 0 < s.length := List.length_pos_iff.mpr hn
      simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    · cases hr
      have hn := maximal_subpart_nonempty hmax
      have hl := congrArg List.length hs
      have : 0 < s.length := List.length_pos_iff.mpr hn
      simp only [List.length_append, List.length_cons] at hl ⊢
      omega

private theorem decodes_texts_eq {bytes : List UInt8} {t1 t2 : List Char}
    (h1 : decodes bytes t1) (h2 : decodes bytes t2) : t1 = t2 := by
  induction t1 generalizing bytes t2 with
  | nil =>
    cases t2 with
    | nil => rfl
    | cons c t2 =>
      obtain ⟨_, h, _⟩ := h2
      change bytes = [] at h1
      subst bytes
      exact (decodes_first_character_nil _ (decodes_first_some_iff.mp h)).elim
  | cons c t1 ih =>
    obtain ⟨rest1, d1, g1⟩ := h1
    cases t2 with
    | nil =>
      change bytes = [] at h2
      subst bytes
      exact (decodes_first_character_nil _ (decodes_first_some_iff.mp d1)).elim
    | cons c2 t2 =>
      obtain ⟨rest2, d2, g2⟩ := h2
      have e := (exactly_one_first_decoding_proved bytes).unique d1 d2
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [ih g1 g2]

theorem exactly_one_decoding_proved : exactly_one_decoding := by
  intro bytes
  refine existsUnique_of_exists_of_unique ?_ (fun _ _ => decodes_texts_eq)
  induction hn : bytes.length using Nat.strongRecOn generalizing bytes with
  | ind n ih =>
    obtain ⟨result, hr⟩ := (exactly_one_first_decoding_proved bytes).exists
    cases result with
    | none =>
      exact ⟨[], (decodes_first_none_iff_empty_proved bytes none hr).mp rfl⟩
    | some result =>
      obtain ⟨cp, rest⟩ := result
      obtain ⟨text, ht⟩ := ih rest.length (by have := first_progress bytes cp rest hr; omega) rest rfl
      exact ⟨cp :: text, rest, hr, ht⟩


/-! # Agreement with Lean's decoder on complete, valid buffers -/

private theorem encoding_eq_utf8EncodeChar (c : Char) (seq : List UInt8)
    (h : encoding c.val = some seq) : seq = String.utf8EncodeChar c := by
  obtain ⟨h, rfl⟩ | ⟨h, h₂, rfl⟩ | ⟨h, h₃, rfl⟩ | ⟨h, h₄, rfl⟩ :=
    SpecCheck.encoding_cases c.val seq h
  · rw [String.utf8EncodeChar, ite_eq_left (by omega)]
  · rw [String.utf8EncodeChar, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.mod_eq_of_lt (by omega : c.val.toNat / 64 < 32), Nat.add_comm 192]
    simp only [Nat.add_comm 128]
  · rw [String.utf8EncodeChar, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega),
      Nat.mod_eq_of_lt (by omega : c.val.toNat / 4096 < 16), Nat.add_comm 224]
    simp only [Nat.add_comm 128]
  · rw [String.utf8EncodeChar, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega),
      Nat.mod_eq_of_lt (by omega : c.val.toNat / 262144 < 8), Nat.add_comm 240]
    simp only [Nat.add_comm 128]

private theorem encodes_text_agrees (bytes : List UInt8) (text : List Char)
    (h : encodes_text text bytes) : decodes bytes text ∧ bytes.toByteArray = text.utf8Encode := by
  induction text generalizing bytes with
  | nil =>
    change bytes = [] at h
    subst bytes
    exact ⟨rfl, rfl⟩
  | cons c more ih =>
    obtain ⟨seq, rest, rfl, hseq, hrest⟩ := h
    obtain ⟨hdecodes, hencode⟩ := ih rest hrest
    have hfirst : decodes_first (seq ++ rest) (some (c, rest)) := by
      exact decodes_first_some_iff.mpr (Or.inl ⟨c, rest, ⟨seq, hseq, rfl⟩, rfl⟩)
    refine ⟨⟨rest, hfirst, hdecodes⟩, ?_⟩
    rw [List.toByteArray_append, hencode, List.utf8Encode_cons, List.utf8Encode_singleton,
      encoding_eq_utf8EncodeChar c seq hseq.2]

theorem decodes_matches_lean_proved : decodes_matches_lean := by
  intro text buffer h
  obtain ⟨hdecodes, hencode⟩ := encodes_text_agrees buffer text h
  exact ⟨hdecodes, by simp [hencode]⟩


/-! # Explicit certificates for the decoding examples -/

-- Discharge a concrete impossible encoding using the four specified shapes.
macro "exclude_encoding" he:ident : tactic => `(tactic| (
  have hscalar := ($he).1
  have hcases := SpecCheck.encoding_cases _ _ ($he).2
  clear $he
  simp [is_unicode_scalar, is_surrogate_code_point, UInt32.le_iff_toNat_le,
    UInt32.toNat_ofNat] at hscalar
  rcases hcases with ⟨_, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
  all_goals
    (try simp only [List.append_eq, List.cons_append, List.nil_append, List.append_nil,
      List.cons.injEq, List.cons_ne_nil, true_and, and_true, and_false, false_and] at *) <;>
    (try subst_vars) <;>
    (try simp only [List.append_eq, List.cons_append, List.nil_append, List.append_nil,
      List.cons.injEq, List.cons_ne_nil, true_and, and_true, and_false, false_and] at *) <;>
    (try simp only [← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt8.toNat_ofNat, Nat.reduceMod, Nat.reducePow] at *) <;>
    omega))



theorem is_maximal_subpart_example_proved : is_maximal_subpart_example := by
  have hvalid : is_valid_sequence [0xF0, 0x9F, 0x98, 0x80] :=
    ⟨0x1F600, by decide, by decide⟩
  have hincomplete : is_incomplete_sequence [0xF0, 0x9F, 0x98] :=
    ⟨by simp, [0x80], by simp, hvalid⟩
  have hnoStart : ¬ begins_with_valid_sequence [0xF0, 0x9F, 0x98, 0x41] := by
    rintro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
  have hnoCompletion (rest : List UInt8) :
      ¬ is_valid_sequence ([0xF0, 0x9F, 0x98, 0x41] ++ rest) := by
    rintro ⟨cp, he⟩
    exclude_encoding he
  refine ⟨hvalid, hincomplete, hnoCompletion [], Or.inr ?_⟩
  refine ⟨hnoStart, ⟨[0x41], rfl⟩, hincomplete, ?_⟩
  intro b more
  dsimp only
  rintro ⟨rest, hprefix⟩
  have hlast : b = 0x41 ∧ more = [] ∧ rest = [] := by
    simpa using hprefix
  obtain ⟨rfl, rfl, _⟩ := hlast
  rintro ⟨_, completion, _, hcompleted⟩
  exact hnoCompletion completion hcompleted

private theorem scalar_certificate (cp : Char) (seq rest : List UInt8)
    (he : encodes seq cp.val) :
    decodes_first (seq ++ rest) (some (cp, rest)) :=
  decodes_first_some_iff.mpr (Or.inl ⟨cp, rest, ⟨seq, he, rfl⟩, rfl⟩)

private theorem replacement_certificate (b : UInt8) (more s rest : List UInt8)
    (heq : s ++ rest = b :: more)
    (hs : (¬ begins_with_valid_sequence (b :: more)) → is_maximal_subpart s (b :: more))
    (hn : ¬ begins_with_valid_sequence (b :: more)) :
    decodes_first (b :: more) (some (replacement_char, rest)) :=
  decodes_first_some_iff.mpr (Or.inr ⟨s, rest, hs hn, heq, rfl⟩)

private theorem example_ascii_A_B : decodes_first [65, 66] (some ('A', [66])) := by
  exact scalar_certificate 'A' [65] [66] (by unfold encodes; decide)
private theorem example_ascii_B : decodes_first [66] (some ('B', [])) := by
  exact scalar_certificate 'B' [66] [] (by unfold encodes; decide)
private theorem example_copyright : decodes_first [194, 169] (some ('©', [])) := by
  exact scalar_certificate '©' [194, 169] [] (by unfold encodes; decide)
private theorem example_lead_then_ascii : decodes_first [194, 65] (some (replacement_char, [65])) := by
  apply replacement_certificate 194 [65] [194] [65] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[65], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128], by decide, 128, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_ascii_A : decodes_first [65] (some ('A', [])) := by
  exact scalar_certificate 'A' [65] [] (by unfold encodes; decide)
private theorem example_overlong_lead : decodes_first [192, 128] (some (replacement_char, [128])) := by
  apply replacement_certificate 192 [128] [192] [128] rfl
  · intro hn
    refine Or.inl ⟨hn, ?_, rfl⟩
    intro ⟨_, suffix, _, cp, he⟩
    exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_continuation : decodes_first [128] (some (replacement_char, [])) := by
  apply replacement_certificate 128 [] [128] [] rfl
  · intro hn
    refine Or.inl ⟨hn, ?_, rfl⟩
    intro ⟨_, suffix, _, cp, he⟩
    exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_unfinished_two : decodes_first [194] (some (replacement_char, [])) := by
  apply replacement_certificate 194 [] [194] [] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128], by decide, 128, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_restarted_two : decodes_first [194, 194, 169] (some (replacement_char, [194, 169])) := by
  apply replacement_certificate 194 [194, 169] [194] [194, 169] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[194, 169], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128], by decide, 128, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_ascii_H : decodes_first [72, 194, 169, 255] (some ('H', [194, 169, 255])) := by
  exact scalar_certificate 'H' [72] [194, 169, 255] (by unfold encodes; decide)
private theorem example_copyright_then_bad : decodes_first [194, 169, 255] (some ('©', [255])) := by
  exact scalar_certificate '©' [194, 169] [255] (by unfold encodes; decide)
private theorem example_bad_byte : decodes_first [255] (some (replacement_char, [])) := by
  apply replacement_certificate 255 [] [255] [] rfl
  · intro hn
    refine Or.inl ⟨hn, ?_, rfl⟩
    intro ⟨_, suffix, _, cp, he⟩
    exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_euro : decodes_first [226, 130, 172] (some ('€', [])) := by
  exact scalar_certificate '€' [226, 130, 172] [] (by unfold encodes; decide)
private theorem example_grinning_face : decodes_first [240, 159, 152, 128] (some ('😀', [])) := by
  exact scalar_certificate '😀' [240, 159, 152, 128] [] (by unfold encodes; decide)
private theorem example_unfinished_three : decodes_first [226, 130] (some (replacement_char, [])) := by
  apply replacement_certificate 226 [130] [226, 130] [] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [172], by decide, 8364, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_three_then_ascii : decodes_first [226, 130, 65] (some (replacement_char, [65])) := by
  apply replacement_certificate 226 [130, 65] [226, 130] [65] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[65], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [172], by decide, 8364, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_unfinished_four : decodes_first [240, 159, 152] (some (replacement_char, [])) := by
  apply replacement_certificate 240 [159, 152] [240, 159, 152] [] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128], by decide, 128512, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_four_then_ascii : decodes_first [240, 159, 152, 65] (some (replacement_char, [65])) := by
  apply replacement_certificate 240 [159, 152, 65] [240, 159, 152] [65] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[65], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128], by decide, 128512, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_overlong_three : decodes_first [224, 128, 128] (some (replacement_char, [128, 128])) := by
  apply replacement_certificate 224 [128, 128] [224] [128, 128] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[128, 128], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [160, 128], by decide, 2048, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_two_continuations : decodes_first [128, 128] (some (replacement_char, [128])) := by
  apply replacement_certificate 128 [128] [128] [128] rfl
  · intro hn
    refine Or.inl ⟨hn, ?_, rfl⟩
    intro ⟨_, suffix, _, cp, he⟩
    exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_surrogate : decodes_first [237, 160, 128] (some (replacement_char, [160, 128])) := by
  apply replacement_certificate 237 [160, 128] [237] [160, 128] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[160, 128], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128, 128], by decide, 53248, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_surrogate_tail : decodes_first [160, 128] (some (replacement_char, [128])) := by
  apply replacement_certificate 160 [128] [160] [128] rfl
  · intro hn
    refine Or.inl ⟨hn, ?_, rfl⟩
    intro ⟨_, suffix, _, cp, he⟩
    exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_above_unicode : decodes_first [244, 144, 128, 128] (some (replacement_char, [144, 128, 128])) := by
  apply replacement_certificate 244 [144, 128, 128] [244] [144, 128, 128] rfl
  · intro hn
    refine Or.inr ⟨hn, ⟨[144, 128, 128], rfl⟩, ?_, ?_⟩
    · exact ⟨by decide, [128, 128, 128], by decide, 1048576, by unfold encodes; decide⟩
    · intro c extra
      dsimp only
      intro ⟨tail, htail⟩ ⟨_, suffix, _, cp, he⟩
      exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he
private theorem example_above_unicode_tail : decodes_first [144, 128, 128] (some (replacement_char, [128, 128])) := by
  apply replacement_certificate 144 [128, 128] [144] [128, 128] rfl
  · intro hn
    refine Or.inl ⟨hn, ?_, rfl⟩
    intro ⟨_, suffix, _, cp, he⟩
    exclude_encoding he
  · intro ⟨cp, rest, seq, he, hseq⟩
    exclude_encoding he

theorem decodes_examples_proved : decodes_examples := by
  unfold decodes_examples
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · exact ⟨[66], example_ascii_A_B, ⟨[], example_ascii_B, rfl⟩⟩
  · exact ⟨[], example_copyright, rfl⟩
  · exact ⟨[65], example_lead_then_ascii, ⟨[], example_ascii_A, rfl⟩⟩
  · exact ⟨[128], example_overlong_lead, ⟨[], example_continuation, rfl⟩⟩
  · exact ⟨[], example_unfinished_two, rfl⟩
  · exact ⟨[194, 169], example_restarted_two, ⟨[], example_copyright, rfl⟩⟩
  · exact ⟨[194, 169, 255], example_ascii_H, ⟨[255], example_copyright_then_bad, ⟨[], example_bad_byte, rfl⟩⟩⟩
  · exact ⟨[], example_euro, rfl⟩
  · exact ⟨[], example_grinning_face, rfl⟩
  · exact ⟨[], example_unfinished_three, rfl⟩
  · exact ⟨[65], example_three_then_ascii, ⟨[], example_ascii_A, rfl⟩⟩
  · exact ⟨[], example_unfinished_four, rfl⟩
  · exact ⟨[65], example_four_then_ascii, ⟨[], example_ascii_A, rfl⟩⟩
  · exact ⟨[128, 128], example_overlong_three, ⟨[128], example_two_continuations, ⟨[], example_continuation, rfl⟩⟩⟩
  · exact ⟨[160, 128], example_surrogate, ⟨[128], example_surrogate_tail, ⟨[], example_continuation, rfl⟩⟩⟩
  · exact ⟨[144, 128, 128], example_above_unicode, ⟨[128, 128], example_above_unicode_tail, ⟨[128], example_two_continuations, ⟨[], example_continuation, rfl⟩⟩⟩⟩

theorem utf8_streaming_decoder_decodes_correctly_implies_buffer_safe_proved :
    utf8_streaming_decoder_decodes_correctly_implies_buffer_safe := by
  intro D correct buffers rest full hFull
  let bytes := concat_buffer_bytes buffers ++ rest
  let tail := [rest.toByteArray]
  have partition : bytes.toByteArray.toList = concat_buffer_bytes (buffers ++ tail) := by
    rw [SpecCheck.toByteArray_toList]
    simp [bytes, tail, concat_buffer_bytes, SpecCheck.toByteArray_toList]
  have hRun := correct bytes.toByteArray (buffers ++ tail) partition
  rw [SpecCheck.toByteArray_toList] at hRun
  have output : run_decoder D (buffers ++ tail) = full :=
    String.toList_injective ((exactly_one_decoding_proved bytes).unique hRun hFull)
  rw [← output]
  change ∃ more : String, ((feed D buffers).run D.start_state).1 ++ more =
    (let (text, state) := (feed D (buffers ++ tail)).run D.start_state
     text ++ D.decode_done state)
  rw [SpecCheck.feed_append]
  cases (feed D buffers).run D.start_state with
  | mk text next =>
    dsimp only
    cases (feed D tail).run next with
    | mk more finalState =>
      exact ⟨more ++ D.decode_done finalState, String.append_assoc.symm⟩

theorem utf8_streaming_decoder_prompt_with_delay_zero_proved :
    utf8_streaming_decoder_prompt_with_delay_zero := by
  simp only [utf8_streaming_decoder_prompt_with_delay_zero,
    UTF8_Streaming_Decoder.strictly_prompt,
    UTF8_Streaming_Decoder.prompt_with_delay, Nat.sub_zero, List.take_length,
    iff_self, implies_true]

end Bereston.UTF8.Spec
