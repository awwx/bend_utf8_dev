/-
Utf8Proofs.lean -- main file of the shared pure layer (namespace `Utf8Pure`).

Specification checks: Utf8Laws -> Utf8Check.
Implementation proofs: Utf8Bits -> Utf8Ref -> Utf8Table -> Utf8Proofs.

EXPORTED DEFINITIONS (Utf8Ref.lean; stable)
  isCont isLead1 isLead2 isLead3 isLead4 : UInt8 -> Bool   byte-range classes
  secondOk b1 b2 : Bool       restricted second byte after E0/ED/F0/F4
  isVS  : List UInt8 -> Bool  whole valid sequence (Unicode Table 3-7)
  isVSP : List UInt8 -> Bool  valid sequence prefix
  cpOf  : List UInt8 -> UInt32  code point of a valid sequence, shift/mask form
  charOf : List UInt8 -> Char   character of a valid sequence
  State := List UInt8         pending bytes ([] or a VSP that is not a VS)
  stepFresh, step : State -> UInt8 -> State x List Char
  decodeByteArray, decodeDone
  RefDecoder : UTF8_Streaming_Decoder
 (Utf8Proofs.lean)
  run       list-based model of decodeByteArray
  decodeAll pure whole-buffer decoder (decodes_iff)
  Pending   state invariant
 (Utf8Bits.lean) enc32, encoding_eq : encoding cp = if cp.toNat < 0x200000 then some (enc32 cp) else none
 (Utf8Table.lean) completion (bytes completing a pending state)
 Each file's header lists its own exports.

SPEC LAWS (imported from Utf8Check; each `<law>_proved : <law>`)
  is_surrogate_code_point_examples_proved
  begins_with_encoding_of_scalar_unique_proved
  not_incomplete_sequence_extended_proved exactly_one_maximal_subpart_proved
  exactly_one_first_decoding_proved exactly_one_decoding_proved
  decodes_first_none_iff_empty_proved
  decodes_examples_proved
STREAMING
  utf8_decodes_RefDecoder utf8_decode_buffer_safe_RefDecoder
  utf8_decode_buffer_prompt_RefDecoder
  RefDecoder_correct : UTF8_Streaming_Decoder.Correct RefDecoder

SUPPORTING LEMMAS
  table:   encodes_iff (encodes seq cp <-> isVS seq ∧ cp = cpOf seq),
           isVS_iff (valid_sequence), is_incomplete_sequence_iff,
           encodes_one/two/three/four (ranges + shift/mask value per length),
           is_unicode_scalar_iff (toNat form), cpOf_one..four (toNat form),
           secondOk_iff, isCont_iff, isLead1..4_iff, lead1_not..lead3_not, isVS_isVSP, isVSP_prefix, isVS_not_proper,
           isVSP_of_isVS_append, isVSP_extends, completion_spec, isVS_length
  step:    step_nil, step_complete, step_extend, step_bad_fresh,
           step_bad_pending, run_append, feed_eq, decoded_eq, decoded_so_far_eq
  state:   step_pending, run_pending, pending_length (≤ 3)
  output:  step_out_scalar, run_out_scalar,
           decodeDone_out_scalar, decoded_scalar (every output code point is a
           Unicode scalar; U+FFFD is one: replacement_char_scalar)
  decoding: decodes_decodeAll, decodes_iff, run_decodes, run_complete,
           df_scalar, df_fresh_bad, df_pending_bad, df_pending_end

TRUST: everything is kernel-checked (decide, omega, simp); no bv_decide or
native code.  Axioms: at most propext, Classical.choice, Quot.sound.
Arithmetic bridges: the byte shape lemmas in Utf8Check give Nat arithmetic
on cp.toNat, Utf8Table cpOf_one/two/three/four
(shift/mask cpOf -> Nat arithmetic), secondOk_iff, isLead*_iff, isCont_iff.
CHECK TIME: about 6 s per Lean version for the whole layer (was 57 s); see
IMPROVEMENT.txt for what made the first version slow.
-/
import derived.Utf8Check
import derived.Utf8Table

namespace Utf8Pure

/-! ## Spec predicates ⇔ table predicates -/

theorem isVS_iff (seq : List UInt8) : valid_sequence seq ↔ isVS seq = true :=
  ⟨fun ⟨_, h⟩ => (isVS_of_encodes _ _ h).1, fun h => ⟨_, encodes_of_isVS _ h⟩⟩

theorem is_incomplete_sequence_iff (l : List UInt8) :
    is_incomplete_sequence l ↔ isVSP l = true ∧ isVS l = false := by
  simp only [is_incomplete_sequence, isVS_iff]
  constructor
  · rintro ⟨hne, rest, hrest, h⟩
    obtain ⟨next, tail, rfl⟩ := List.exists_cons_of_ne_nil hrest
    refine ⟨isVSP_of_isVS_append _ _ hne h, Bool.eq_false_iff.mpr ?_⟩
    intro hv
    have he := isVS_not_proper l next tail hv
    rw [isVS_isVSP _ h] at he
    cases he
  · rintro ⟨hp, hv⟩
    obtain ⟨rest, h⟩ := isVSP_extends _ hp
    refine ⟨?_, rest, ?_, h⟩
    · rintro rfl
      simp [isVSP] at hp
    · rintro rfl
      simp [hv] at h

theorem isVSP_prefix (l m : List UInt8) (hne : l ≠ []) (h : isVSP (l ++ m) = true) :
    isVSP l = true := by
  obtain ⟨r, hr⟩ := isVSP_extends _ h
  exact isVSP_of_isVS_append l (m ++ r) hne (by simpa using hr)

/-- Two valid sequences at the front of the same bytes are equal. -/
theorem vs_front_eq (s1 s2 r1 r2 : List UInt8) (h1 : isVS s1 = true) (h2 : isVS s2 = true)
    (h : s1 ++ r1 = s2 ++ r2) : s1 = s2 := by
  rcases List.append_eq_append_iff.mp h with ⟨a, hs, _⟩ | ⟨c, hs, _⟩
  · cases a with
    | nil => simpa using hs.symm
    | cons x e =>
      have := isVS_not_proper s1 x e h1
      rw [← hs, isVS_isVSP _ h2] at this; cases this
  · cases c with
    | nil => simpa using hs
    | cons x e =>
      have := isVS_not_proper s2 x e h2
      rw [← hs, isVS_isVSP _ h1] at this; cases this

/-! ## The four ways the first code point is decided -/

theorem df_replaced (b1 : UInt8) (more s rest : List UInt8) (hs : s ++ rest = b1 :: more)
    (hv : isVSP s = true ∨ s = [b1])
    (hlong : ∀ c extra, is_prefix (s ++ c :: extra) (b1 :: more) → isVSP (s ++ c :: extra) = false)
    (hno : ∀ seq rest', seq ++ rest' = b1 :: more → isVS seq = false) :
    decodes_first (b1 :: more) (some (replacement_char, rest)) := by
  have hn : ¬ begins_with_valid_sequence (b1 :: more) := by
    intro ⟨cp, rest', seq, enc, eq⟩
    have := (encodes_iff _ _).1 enc
    rw [hno seq rest' eq] at this; cases this.1
  refine decodes_first_some_iff.mpr (Or.inr ⟨s, rest, ?_, hs, rfl⟩)
  have hmax : ∀ c extra, is_prefix (s ++ c :: extra) (b1 :: more) →
      ¬ is_incomplete_sequence (s ++ c :: extra) := by
    intro c extra hp
    rw [is_incomplete_sequence_iff, hlong c extra hp]
    simp
  rcases hv with hv | rfl
  · exact Or.inr ⟨hn, ⟨rest, hs⟩, (is_incomplete_sequence_iff _).mpr
      ⟨hv, hno s rest hs⟩, hmax⟩
  · by_cases hb : is_incomplete_sequence [b1]
    · exact Or.inr ⟨hn, ⟨rest, hs⟩, hb, hmax⟩
    · exact Or.inl ⟨hn, hb, rfl⟩

theorem charOf_val_of_isVS (q : List UInt8) (h : isVS q = true) :
    (charOf q).val = cpOf q := by
  let c : Char := ⟨cpOf q, (is_unicode_scalar_matches_char_proved _).mp (encodes_of_isVS q h).1⟩
  exact congrArg Char.val (Char.ofNat_toNat c)

theorem df_scalar (q r : List UInt8) (h : isVS q = true) :
    decodes_first (q ++ r) (some (charOf q, r)) := by
  refine decodes_first_some_iff.mpr (Or.inl ⟨charOf q, r, ⟨q, ?_, rfl⟩, rfl⟩)
  rw [charOf_val_of_isVS _ h]
  exact encodes_of_isVS _ h

theorem df_fresh_bad (b : UInt8) (r : List UInt8) (h : isVSP [b] = false) :
    decodes_first (b :: r) (some (replacement_char, r)) := by
  apply df_replaced b r [b] r rfl (Or.inr rfl)
  · intro c extra _
    apply Bool.eq_false_iff.mpr; intro hv
    rw [isVSP_prefix [b] _ (by simp) hv] at h; cases h
  · intro seq rest' eq
    cases seq with
    | nil => rfl
    | cons x e =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, _⟩ := eq
      apply Bool.eq_false_iff.mpr; intro hv
      rw [isVSP_of_isVS_append [x] e (by simp) hv] at h; cases h

theorem df_pending_bad (p : List UInt8) (b : UInt8) (r : List UInt8) (hne : p ≠ [])
    (hp : isVSP p = true) (hpv : isVS p = false) (hb : isVSP (p ++ [b]) = false) :
    decodes_first (p ++ b :: r) (some (replacement_char, b :: r)) := by
  obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.cons_append]
  apply df_replaced a (p' ++ b :: r) (a :: p') (b :: r) rfl (Or.inl hp)
  · intro c extra ⟨t, ht⟩
    rw [← List.cons_append, List.append_assoc] at ht
    have ht := List.append_cancel_left ht
    simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨rfl, _⟩ := ht
    apply Bool.eq_false_iff.mpr; intro hv
    rw [isVSP_prefix (a :: p' ++ [c]) extra (by simp) (by simpa using hv)] at hb; cases hb
  · intro seq rest' eq
    rw [← List.cons_append] at eq
    apply Bool.eq_false_iff.mpr; intro hs
    rcases List.append_eq_append_iff.mp eq with ⟨a', hp', _⟩ | ⟨c', hseq, h2⟩
    · cases a' with
      | nil => simp at hp'; subst hp'; rw [hs] at hpv; cases hpv
      | cons x e =>
        have := isVS_not_proper seq x e hs
        rw [← hp', hp] at this; cases this
    · cases c' with
      | nil => simp at hseq; rw [hseq, hpv] at hs; cases hs
      | cons x e =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨hbx, _⟩ := h2
        rw [← hbx] at hseq
        rw [hseq] at hs
        have := isVSP_of_isVS_append (a :: p' ++ [b]) e (by simp) (by simpa using hs)
        rw [this] at hb; cases hb

theorem df_pending_end (p : List UInt8) (hne : p ≠ [])
    (hp : isVSP p = true) (hpv : isVS p = false) :
    decodes_first p (some (replacement_char, [])) := by
  obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hne
  apply df_replaced a p' (a :: p') [] (by simp) (Or.inl hp)
  · intro c extra ⟨t, ht⟩
    have := congrArg List.length ht
    simp at this
  · intro seq rest' eq
    apply Bool.eq_false_iff.mpr; intro hs
    cases rest' with
    | nil => simp at eq; rw [eq, hpv] at hs; cases hs
    | cons x e =>
      have := isVS_not_proper seq x e hs
      rw [eq, hp] at this; cases this


/-! ## The decoder as a right-recursive run, and its equations -/

/-- Final state and output of stepping through a list of bytes from pending state `p`. -/
def run : State → List UInt8 → State × List Char
  | p, [] => (p, [])
  | p, b :: bs => ((run (step p b).1 bs).1, (step p b).2 ++ (run (step p b).1 bs).2)

theorem run_append (xs : List UInt8) : ∀ (p : State) (ys : List UInt8),
    run p (xs ++ ys) = ((run (run p xs).1 ys).1, (run p xs).2 ++ (run (run p xs).1 ys).2) := by
  induction xs with
  | nil => intro p ys; simp [run]
  | cons b xs ih => intro p ys; simp [run, ih, List.append_assoc]

private theorem ofList_append (left right : List Char) :
    String.ofList (left ++ right) = String.ofList left ++ String.ofList right := by
  apply String.toList_injective
  simp [String.toList_append]

private theorem toList_loop_acc (buf : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop buf i acc = acc.reverse ++ ByteArray.toList.loop buf i [] := by
  rw [ByteArray.toList.loop.eq_def (bs := buf) i acc,
    ByteArray.toList.loop.eq_def (bs := buf) i []]
  split
  · rw [toList_loop_acc buf (i + 1) (buf.get! i :: acc),
      toList_loop_acc buf (i + 1) [buf.get! i]]
    simp [List.reverse_cons, List.append_assoc]
  · simp
termination_by buf.size - i

private theorem toList_loop_cons (buf : ByteArray) (i : Nat) (h : i < buf.size) :
    ByteArray.toList.loop buf i [] = buf[i] :: ByteArray.toList.loop buf (i + 1) [] := by
  rw [ByteArray.toList.loop.eq_def buf i []]
  simp only [h, ↓reduceIte, toList_loop_acc buf (i + 1) [buf.get! i]]
  simp [getElem!_pos, h, ByteArray.get!]
  rfl

private theorem foldl_push (chars : List Char) (text : String) :
    chars.foldl String.push text = text ++ String.ofList chars := by
  apply String.toList_injective
  induction chars generalizing text with
  | nil => simp
  | cons c rest ih =>
    simpa [String.toList_append, String.toList_push, List.append_assoc] using ih (text.push c)

private theorem step_ascii (b : UInt8) (h : isLead1 b = true) :
    step [] b = ([], [Char.ofNat b.toNat]) := by
  simp [step, isVS, h, charOf, cpOf]

private theorem decodeByteArray_eq (buf : ByteArray) (i : Nat) (s : State) (text : String) :
    decodeByteArray buf i s text =
      ((run s (ByteArray.toList.loop buf i [])).1,
        text ++ String.ofList (run s (ByteArray.toList.loop buf i [])).2) := by
  rw [decodeByteArray.eq_def]
  split
  · next h =>
    rw [toList_loop_cons buf i h]
    dsimp only
    split
    · next fast =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at fast
      obtain ⟨rfl, ascii⟩ := fast
      have push_eq : text.push (Char.ofNat (buf[i]).toNat) =
          text ++ String.ofList [Char.ofNat (buf[i]).toNat] :=
        foldl_push [_] text
      simp only [run, step_ascii _ ascii, decodeByteArray_eq buf (i + 1), push_eq,
        ofList_append, String.append_assoc]
    · simp only [run, decodeByteArray_eq buf (i + 1), foldl_push, ofList_append, String.append_assoc]
  · next h =>
    simp [ByteArray.toList.loop.eq_def buf i [], h, run]
termination_by buf.size - i

private theorem decodeByteArray_start (buf : ByteArray) (s : State) :
    decodeByteArray buf 0 s "" =
      ((run s buf.toList).1, String.ofList (run s buf.toList).2) := by
  simp [decodeByteArray_eq, ByteArray.toList]

theorem feed_eq (bufs : List ByteArray) (s : RefDecoder.State) :
    (feed RefDecoder bufs).run s =
      (String.ofList (run s (bufs.map ByteArray.toList).flatten).2,
        (run s (bufs.map ByteArray.toList).flatten).1) := by
  induction bufs generalizing s with
  | nil => rfl
  | cons buf rest ih =>
    have h : RefDecoder.decode_buffer s buf =
        (String.ofList (run s buf.toList).2, (run s buf.toList).1) :=
      congrArg Prod.swap (decodeByteArray_start buf s)
    rw [Utf8SpecCheck.feed_cons RefDecoder buf rest s, h]
    dsimp only
    rw [ih (run s buf.toList).1, List.map_cons, List.flatten_cons,
      run_append buf.toList s (rest.map ByteArray.toList).flatten]
    simp only [ofList_append]
    rfl

theorem step_nil (b : UInt8) : step [] b = stepFresh b := by
  simp [step, stepFresh]

/-- The invariant on the decoder state. -/
def Pending (p : State) : Prop := p = [] ∨ (isVSP p = true ∧ isVS p = false)

theorem step_pending (p : State) (b : UInt8) (_hp : Pending p) : Pending (step p b).1 := by
  unfold step
  by_cases h1 : isVS (p ++ [b]) = true
  · simp [h1, Pending]
  by_cases h2 : isVSP (p ++ [b]) = true
  · simp [h1, h2, Pending]
  by_cases h3 : p.isEmpty = true
  · simp [h1, h2, h3, Pending]
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, stepFresh]
  by_cases g1 : isVS [b] = true
  · simp [g1, Pending]
  by_cases g2 : isVSP [b] = true
  · simp [g1, g2, Pending]
  · simp [g1, g2, Pending]

theorem run_pending (bs : List UInt8) : ∀ p, Pending p → Pending (run p bs).1 := by
  induction bs with
  | nil => intro p hp; exact hp
  | cons b bs ih => intro p hp; exact ih _ (step_pending p b hp)

theorem decodeDone_pending (p : State) (hne : p ≠ []) : decodeDone p = [replacement_char] := by
  cases p with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

/-! ## The decoder output satisfies `decodes` -/

theorem decodes_cons (cp : Char) (t : List Char) (bytes rest : List UInt8)
    (h1 : decodes_first bytes (some (cp, rest))) (h2 : decodes rest t) :
    decodes bytes (cp :: t) := ⟨rest, h1, h2⟩

theorem run_decodes (bytes : List UInt8) : ∀ p, Pending p →
    decodes (p ++ bytes) ((run p bytes).2 ++ decodeDone (run p bytes).1) := by
  induction bytes with
  | nil =>
    intro p hp
    rcases hp with rfl | ⟨hp, hpv⟩
    · rfl
    · have hne : p ≠ [] := by rintro rfl; cases hp
      simp only [run, List.append_nil, List.nil_append, decodeDone_pending p hne]
      exact decodes_cons _ _ _ [] (df_pending_end p hne hp hpv) rfl
  | cons b r ih =>
    have fresh : decodes (b :: r)
        ((stepFresh b).2 ++ ((run (stepFresh b).1 r).2 ++ decodeDone (run (stepFresh b).1 r).1)) := by
      unfold stepFresh
      by_cases g1 : isVS [b] = true
      · simp only [g1, ↓reduceIte, List.singleton_append]
        exact decodes_cons _ _ _ r (df_scalar [b] r g1) (ih [] (Or.inl rfl))
      by_cases g2 : isVSP [b] = true
      · simp only [g1, g2, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        exact ih [b] (Or.inr ⟨g2, by simpa using g1⟩)
      · simp only [g1, g2, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
        exact decodes_cons _ _ _ r (df_fresh_bad b r (by simpa using g2)) (ih [] (Or.inl rfl))
    intro p hp
    by_cases hp0 : p = []
    · subst hp0
      simp only [run, step_nil, List.nil_append, List.append_assoc]
      exact fresh
    rcases hp with hp | ⟨hp, hpv⟩
    · exact absurd hp hp0
    simp only [run, step]
    have hq : p ++ b :: r = (p ++ [b]) ++ r := by simp
    by_cases h1 : isVS (p ++ [b]) = true
    · simp only [h1, ↓reduceIte, List.cons_append]
      rw [hq]
      exact decodes_cons _ _ _ r (df_scalar _ r h1) (ih [] (Or.inl rfl))
    by_cases h2 : isVSP (p ++ [b]) = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [hq]
      exact ih _ (Or.inr ⟨h2, by simpa using h1⟩)
    have h3 : p.isEmpty = false := by cases p <;> simp_all
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.append_assoc]
    exact decodes_cons _ _ _ (b :: r) (df_pending_bad p b r hp0 hp hpv (by simpa using h2)) fresh


/-! ## Whole-buffer decoding laws -/

/-- The pure whole-buffer decoder: run the streaming decoder on one buffer. -/
def decodeAll (bytes : List UInt8) : List Char :=
  (run [] bytes).2 ++ decodeDone (run [] bytes).1

theorem decodes_decodeAll (bytes : List UInt8) : decodes bytes (decodeAll bytes) := by
  have := run_decodes bytes [] (Or.inl rfl)
  simpa [decodeAll] using this

theorem decodes_iff (bytes : List UInt8) (t : List Char) : decodes bytes t ↔ t = decodeAll bytes :=
  ⟨fun h => (exactly_one_decoding_proved bytes).unique h (decodes_decodeAll bytes),
   fun h => h ▸ decodes_decodeAll bytes⟩

/-! ## The streaming laws for `RefDecoder` -/

theorem decoded_eq (bufs : List ByteArray) :
    run_decoder RefDecoder bufs =
      String.ofList (decodeAll (bufs.map ByteArray.toList).flatten) := by
  change (let (text, state) := (feed RefDecoder bufs).run RefDecoder.start_state
    text ++ RefDecoder.decode_done state) = _
  rw [feed_eq bufs RefDecoder.start_state, decodeAll, ofList_append]
  rfl

theorem decoded_so_far_eq (bufs : List ByteArray) :
    decoded_so_far RefDecoder bufs = String.ofList (run [] (bufs.map ByteArray.toList).flatten).2 := by
  show ((feed RefDecoder bufs).run RefDecoder.start_state).1 = _
  rw [feed_eq bufs RefDecoder.start_state]
  rfl

theorem decodeAll_append (xs ys : List UInt8) :
    decodeAll (xs ++ ys) = (run [] xs).2 ++ ((run (run [] xs).1 ys).2 ++
      decodeDone (run (run [] xs).1 ys).1) := by
  simp [decodeAll, run_append, List.append_assoc]

theorem utf8_decodes_RefDecoder : utf8_decodes RefDecoder := by
  intro input bufs partition
  rw [partition]
  simpa [decoded_eq, decodes_utf8, concat_buffer_bytes] using
    decodes_decodeAll (bufs.map ByteArray.toList).flatten

theorem utf8_decode_buffer_safe_RefDecoder : utf8_decode_buffer_safe RefDecoder := by
  intro bufs rest full h
  change decodes _ full.toList at h
  rw [decodes_iff, decodeAll_append] at h
  rw [← String.ofList_toList (s := full), h, ofList_append, decoded_so_far_eq]
  exact ⟨_, rfl⟩

/-- From a pending state, feeding the rest of a valid sequence emits
exactly its code point and returns to the empty state. -/
theorem run_complete (r : List UInt8) : ∀ p : State, r ≠ [] → isVS (p ++ r) = true →
    run p r = ([], [charOf (p ++ r)]) := by
  induction r with
  | nil => intro p h; exact absurd rfl h
  | cons b r ih =>
    intro p _ hv
    cases r with
    | nil =>
      simp [run, step, hv]
    | cons x e =>
      have hq : isVS (p ++ [b]) = false := by
        apply Bool.eq_false_iff.mpr; intro hq
        have := isVS_not_proper (p ++ [b]) x e hq
        rw [show p ++ [b] ++ x :: e = p ++ b :: x :: e by simp, isVS_isVSP _ hv] at this
        cases this
      have hq2 : isVSP (p ++ [b]) = true :=
        isVSP_of_isVS_append (p ++ [b]) (x :: e) (by simp) (by simpa using hv)
      have := ih (p ++ [b]) (by simp) (by simpa using hv)
      have hs : step p b = (p ++ [b], []) := by simp [step, hq, hq2]
      show ((run (step p b).1 (x :: e)).1, (step p b).2 ++ (run (step p b).1 (x :: e)).2) = _
      rw [hs, this]; simp

theorem not_prefix_longer (o : List Char) (c : Char) : ¬ ∃ more : List Char, (o ++ [c]) ++ more = o := by
  intro ⟨m, h⟩
  have := congrArg List.length h
  simp at this

theorem utf8_decode_buffer_prompt_RefDecoder : utf8_decodes_strictly_promptly RefDecoder := by
  intro bufs agreed
  obtain ⟨c, agreed⟩ := agreed
  suffices ∃ rest : List UInt8,
      ¬ ∃ more : List Char,
        ((decoded_so_far RefDecoder bufs).toList ++ [c]) ++ more =
          decodeAll ((bufs.map ByteArray.toList).flatten ++ rest) by
    obtain ⟨rest, notPrefix⟩ := this
    have decodedOutput : decodes_utf8 ((bufs.map ByteArray.toList).flatten ++ rest)
        (String.ofList (decodeAll ((bufs.map ByteArray.toList).flatten ++ rest))) := by
      simpa [decodes_utf8] using decodes_decodeAll ((bufs.map ByteArray.toList).flatten ++ rest)
    obtain ⟨more, h⟩ := agreed rest ⟨_, decodedOutput⟩
    apply notPrefix
    refine ⟨more.toList, ?_⟩
    simpa [String.toList_append] using congrArg String.toList h
  simp only [decoded_so_far_eq, String.toList_ofList]
  have hP := run_pending (bufs.map ByteArray.toList).flatten [] (Or.inl rfl)
  generalize hO : run [] (bufs.map ByteArray.toList).flatten = R at hP
  obtain ⟨P, O⟩ := R
  rcases hP with hP | ⟨hP, hPv⟩
  · subst hP
    refine ⟨[], ?_⟩
    rw [decodeAll_append, hO]
    simp [run, decodeDone]
  have hne : P ≠ [] := by rintro rfl; cases hP
  by_cases hc : c = replacement_char
  · subst hc
    obtain ⟨hv, hcp⟩ := completion_spec P hP hPv
    refine ⟨completion P, ?_⟩
    rw [decodeAll_append, hO]
    have hcne : completion P ≠ [] := by
      intro h; rw [h] at hv; simp at hv; rw [hv] at hPv; cases hPv
    simp only [run_complete _ P hcne hv]
    intro ⟨m, h⟩
    simp [decodeDone] at h
    have he := congrArg Char.val h.1.symm
    rw [charOf_val_of_isVS _ hv] at he
    exact hcp he
  · refine ⟨[], ?_⟩
    rw [decodeAll_append, hO]
    simp only [run, decodeDone_pending P hne]
    intro ⟨m, h⟩
    simp at h
    exact hc h.1

theorem RefDecoder_correct : UTF8_Streaming_Decoder.Correct RefDecoder :=
  ⟨utf8_decodes_RefDecoder, utf8_decode_buffer_safe_RefDecoder, utf8_decode_buffer_prompt_RefDecoder⟩


/-! ## Supporting lemmas for downstream refinement proofs -/

/-! ### Equations for `step` -/

theorem step_complete (p : State) (b : UInt8) (h : isVS (p ++ [b]) = true) :
    step p b = ([], [charOf (p ++ [b])]) := by simp [step, h]

theorem step_extend (p : State) (b : UInt8) (h1 : isVS (p ++ [b]) = false)
    (h2 : isVSP (p ++ [b]) = true) : step p b = (p ++ [b], []) := by simp [step, h1, h2]

theorem step_bad_fresh (b : UInt8) (h : isVSP [b] = false) :
    step [] b = ([], [replacement_char]) := by
  have h1 : isVS [b] = false := by
    apply Bool.eq_false_iff.mpr; intro hv; rw [isVS_isVSP _ hv] at h; cases h
  simp [step, h, h1]

theorem step_bad_pending (p : State) (b : UInt8) (hne : p ≠ []) (h : isVSP (p ++ [b]) = false) :
    step p b = ((stepFresh b).1, replacement_char :: (stepFresh b).2) := by
  have h1 : isVS (p ++ [b]) = false := by
    apply Bool.eq_false_iff.mpr; intro hv; rw [isVS_isVSP _ hv] at h; cases h
  have h3 : p.isEmpty = false := by cases p <;> simp_all
  simp [step, h, h1, h3]

theorem pending_length (p : State) (h : Pending p) : p.length ≤ 3 := by
  rcases h with rfl | ⟨h1, h2⟩
  · simp
  · rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp_all [isVSP, isVS]

/-! ### Code point value in shift/mask form, per length -/

theorem encodes_one (b1 : UInt8) (cp : UInt32) :
    encodes [b1] cp ↔ b1 ≤ 0x7F ∧ cp = b1.toUInt32 := by
  rw [encodes_iff]; simp [isVS, isLead1, cpOf]

theorem encodes_two (b1 b2 : UInt8) (cp : UInt32) :
    encodes [b1, b2] cp ↔ (0xC2 ≤ b1 ∧ b1 ≤ 0xDF) ∧ (0x80 ≤ b2 ∧ b2 ≤ 0xBF) ∧
      cp = ((b1.toUInt32 &&& 0x1F) <<< 6) ||| (b2.toUInt32 &&& 0x3F) := by
  rw [encodes_iff]
  simp only [isVS, isLead2_iff, secondOk_iff, cpOf, Bool.and_eq_true, UInt8.le_iff_toNat_le,
    UInt8.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h3⟩
  · intro ⟨h1, h2, h3⟩; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, h3⟩

theorem encodes_three (b1 b2 b3 : UInt8) (cp : UInt32) :
    encodes [b1, b2, b3] cp ↔ (0xE0 ≤ b1 ∧ b1 ≤ 0xEF) ∧ secondOk b1 b2 = true ∧
      (0x80 ≤ b3 ∧ b3 ≤ 0xBF) ∧
      cp = ((b1.toUInt32 &&& 0x0F) <<< 12) ||| ((b2.toUInt32 &&& 0x3F) <<< 6) |||
        (b3.toUInt32 &&& 0x3F) := by
  rw [encodes_iff]
  simp only [isVS, isLead3, isCont, cpOf, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · intro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem encodes_four (b1 b2 b3 b4 : UInt8) (cp : UInt32) :
    encodes [b1, b2, b3, b4] cp ↔ (0xF0 ≤ b1 ∧ b1 ≤ 0xF4) ∧ secondOk b1 b2 = true ∧
      (0x80 ≤ b3 ∧ b3 ≤ 0xBF) ∧ (0x80 ≤ b4 ∧ b4 ≤ 0xBF) ∧
      cp = ((b1.toUInt32 &&& 0x07) <<< 18) ||| ((b2.toUInt32 &&& 0x3F) <<< 12) |||
        ((b3.toUInt32 &&& 0x3F) <<< 6) ||| (b4.toUInt32 &&& 0x3F) := by
  rw [encodes_iff]
  simp only [isVS, isLead4, isCont, cpOf, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · intro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- No valid sequence is longer than four bytes. -/
theorem isVS_length (seq : List UInt8) (h : isVS seq = true) : 1 ≤ seq.length ∧ seq.length ≤ 4 := by
  rcases seq with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp_all [isVS]

/-! ### Every output code point is a Unicode scalar (so UTF-16-encodable) -/

theorem replacement_char_scalar : is_unicode_scalar replacement_char.val = true :=
  (is_unicode_scalar_matches_char_proved _).mpr replacement_char.valid

theorem step_out_scalar (p : State) (b : UInt8) :
    ∀ c ∈ (step p b).2, is_unicode_scalar c.val = true :=
  fun c _ => (is_unicode_scalar_matches_char_proved _).mpr c.valid

theorem run_out_scalar (bs : List UInt8) (p : State) :
    ∀ c ∈ (run p bs).2, is_unicode_scalar c.val = true :=
  fun c _ => (is_unicode_scalar_matches_char_proved _).mpr c.valid

theorem decodeDone_out_scalar (s : State) :
    ∀ c ∈ decodeDone s, is_unicode_scalar c.val = true :=
  fun c _ => (is_unicode_scalar_matches_char_proved _).mpr c.valid

theorem decoded_scalar (bufs : List ByteArray) :
    ∀ c ∈ (run_decoder RefDecoder bufs).toList, is_unicode_scalar c.val = true :=
  fun c _ => (is_unicode_scalar_matches_char_proved _).mpr c.valid

end Utf8Pure
