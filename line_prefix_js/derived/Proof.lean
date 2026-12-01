import derived.Handler
import derived.PositionDecidable
import PrefixModel
import Utf8Check

namespace LinePrefixJS

private def atLineStart (previous : Option Char) : Bool :=
  decide (previous = none ∨ previous = some '\n')

private def lastAfter (previous : Option Char) : Text → Option Char
  | [] => previous
  | c :: more => lastAfter (some c) more

private def prefixPieces (previous : Option Char) (input : Text) : List Text :=
  ((previous :: input.map some).zip input).map fun (p, c) =>
    (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c]

private def prefixAfter (previous : Option Char) (input : Text) : Text :=
  (prefixPieces previous input).flatten

private theorem prefixAfter_spec (input : Text) : prefix_lines input (prefixAfter none input) := by
  refine ⟨prefixPieces none input, ?_, rfl, ?_⟩
  · simp [prefixPieces, Nat.min_eq_right]
  intro position more
  obtain ⟨pos, valid⟩ := position
  change pos < input.length at more
  cases pos with
  | zero =>
    simp [prefixPieces, transform_at_position, prefix_needed, begins_line, has_more_input, more]
    rfl
  | succ pos =>
    by_cases lf : input[pos] = '\n' <;>
      simp [prefixPieces, transform_at_position, prefix_needed, begins_line,
        previous_char_newline, has_more_input, more, lf] <;> rfl

/-- The per-position rules determine the entire output. -/
theorem prefixLines_unique {input left right : Text}
    (hLeft : prefix_lines input left) (hRight : prefix_lines input right) : left = right := by
  obtain ⟨leftPieces, leftLength, leftOutput, leftAt⟩ := hLeft
  obtain ⟨rightPieces, rightLength, rightOutput, rightAt⟩ := hRight
  have same : leftPieces = rightPieces := by
    apply List.ext_getElem?
    intro pos
    by_cases inBounds : pos < input.length
    · let position : Position input := ⟨pos, Nat.le_of_lt inBounds⟩
      exact (leftAt position inBounds).trans (rightAt position inBounds).symm
    · have leftOutside : leftPieces.length ≤ pos := leftLength ▸ Nat.le_of_not_gt inBounds
      have rightOutside : rightPieces.length ≤ pos := rightLength ▸ Nat.le_of_not_gt inBounds
      rw [List.getElem?_eq_none leftOutside, List.getElem?_eq_none rightOutside]
  rw [leftOutput, rightOutput, same]

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by
  intro input
  have correct := prefixAfter_spec input
  exact ⟨prefixAfter none input, correct, fun _ otherCorrect => prefixLines_unique otherCorrect correct⟩

private theorem prefixAfter_cons (p : Option Char) (c : Char) (more : Text) :
    prefixAfter p (c :: more) =
      (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c] ++
        prefixAfter (some c) more := by
  simp [prefixAfter, prefixPieces, List.append_assoc]

private theorem step_text (out : String) (p : Option Char) (c : Char) :
    ((cond (atLineStart p) (String.append out "> ") out).push c).toList =
      out.toList ++ (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c] := by
  by_cases h : p = none ∨ p = some '\n'
  · simp only [atLineStart, h, decide_true, Bool.cond_true, ↓reduceIte, String.toList_push]
    rw [show String.append out "> " = out ++ "> " from rfl, String.toList_append]
    rfl
  · simp [atLineStart, h, String.toList_push]

private theorem fold_correct (p : Option Char) (out : String) (text : Text) :
    let result := text.foldl step (atLineStart p, out)
    result.1 = atLineStart (lastAfter p text) ∧
      result.2.toList = out.toList ++ prefixAfter p text := by
  induction text generalizing p out with
  | nil => simp [prefixAfter, prefixPieces, lastAfter]
  | cons c more ih =>
    have next : (c == '\n') = atLineStart (some c) := by
      apply Bool.eq_iff_iff.mpr
      simp [atLineStart]
    simp only [List.foldl_cons, step, next]
    simpa only [lastAfter, prefixAfter_cons, step_text, List.append_assoc] using
      ih (some c) ((cond (atLineStart p) (String.append out "> ") out).push c)

private theorem handle_correct (p : Option Char) (chunk : String) :
    (handle (atLineStart p) chunk).1 = atLineStart (lastAfter p chunk.toList) ∧
      (handle (atLineStart p) chunk).2.toList = prefixAfter p chunk.toList := by
  simpa [handle, String.foldl_eq_foldl_toList] using fold_correct p "" chunk.toList

private theorem prefixAfter_append (p : Option Char) (a b : Text) :
    prefixAfter p (a ++ b) = prefixAfter p a ++ prefixAfter (lastAfter p a) b := by
  induction a generalizing p with
  | nil => simp [prefixAfter, prefixPieces, lastAfter]
  | cons c more ih =>
    simp [prefixAfter_cons, lastAfter, ih, List.append_assoc]

private theorem submitted_flatten (text : String) : (submitted text).flatten = text.toList := by
  simp only [submitted]
  split
  · rename_i empty
    simp at empty
    simp [empty]
  · simp

private theorem writes_correct_from (p : Option Char) (chunks : List String) :
    (writes handle (atLineStart p) chunks).flatten =
      prefixAfter p (chunks.map String.toList).flatten := by
  induction chunks generalizing p with
  | nil => simp [writes, prefixAfter, prefixPieces]
  | cons chunk more ih =>
    have ⟨state, text⟩ := handle_correct p chunk
    simp only [writes, List.flatten_append, submitted_flatten, List.map_cons,
      List.flatten_cons, prefixAfter_append]
    rw [state, text, ih]

theorem writes_correct (chunks : List String) :
    prefix_lines (chunks.map String.toList).flatten (writes handle initial chunks).flatten := by
  rw [show initial = atLineStart none from rfl, writes_correct_from]
  exact prefixAfter_spec _

private theorem emissions_flatten (D : Decoder) (state : D.State)
    (buffers : List (List UInt8)) :
    (emissions D state buffers).flatten = decoded.text D (feed D buffers state) := by
  induction buffers generalizing state with
  | nil => simp [emissions, decoded.text, feed]
  | cons buffer more ih =>
    cases h : D.decode_buffer state buffer with
    | mk next text =>
      simp only [emissions, h, List.flatten_cons, ih, feed, feed.then]
      cases feed D more next
      simp [decoded.text, feed.prepend, List.append_assoc]

private theorem encodes_char (c : Char) : encodes ((encoding c.val).getD []) c.val := by
  refine ⟨(Utf8Pure.is_unicode_scalar_matches_char_proved c.val).2 c.valid, ?_⟩
  have h : c.toNat < 0x200000 := by
    have valid := c.valid
    simp only [UInt32.isValidChar] at valid
    change c.val.toNat < _
    omega
  by_cases one : c.toNat < 0x80
  · simp [encoding, Utf8SpecCheck.one_shape, one]
  by_cases two : c.toNat < 0x800
  · simp [encoding, Utf8SpecCheck.one_shape, one, encoding.two, Utf8SpecCheck.two_shape, two]
  by_cases three : c.toNat < 0x10000
  · simp [encoding, Utf8SpecCheck.one_shape, one, encoding.two, Utf8SpecCheck.two_shape, two,
      encoding.three, Utf8SpecCheck.three_shape, three]
  · simp [encoding, Utf8SpecCheck.one_shape, one, encoding.two, Utf8SpecCheck.two_shape, two,
      encoding.three, Utf8SpecCheck.three_shape, three, encoding.four, Utf8SpecCheck.four_shape, h]

theorem encodeText_valid (text : Text) : encodes_text (encodeText text) text := by
  induction text with
  | nil => rfl
  | cons c more ih =>
    exact ⟨_, _, encodes_char c, rfl, ih⟩

private theorem encodeText_chunks (chunks : List Text) :
    (chunks.map encodeText).flatten = encodeText chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons chunk more ih =>
    simp only [List.map_cons, List.flatten_cons, encodeText, List.flatMap_append] at ih ⊢
    rw [ih]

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
  have decodedByNode : decodes bytes (emissions D D.start buffers).flatten := by
    rw [emissions_flatten, ← partition]
    exact node.1 buffers
  refine ⟨writes handle initial chunks, rfl, ⟨_, decodedByNode⟩, ?_⟩
  intro decodedText inputDecodes
  have inputText : (chunks.map String.toList).flatten = decodedText :=
    delivery.trans (Utf8Pure.decodes_unique_proved _ _ _ decodedByNode inputDecodes)
  have correct := writes_correct chunks
  rw [inputText] at correct
  have outputBytes := encodeText_chunks (writes handle initial chunks)
  exact ⟨correct, outputBytes, outputBytes ▸ encodeText_valid _⟩

end LinePrefixJS
