import Init.Data.String.Lemmas.Intercalate
import derived.Program
import derived.PositionDecidable
import derived.UTF8_Solution

namespace LinePrefixJS

open NodeModel

private def atLineStart (previous : Option Char) : Bool :=
  decide (previous = none ∨ previous = some '\n')

private def lastAfter (previous : Option Char) : List Char → Option Char
  | [] => previous
  | c :: more => lastAfter (some c) more

private def prefixPieces (previous : Option Char) (input : List Char) : List (List Char) :=
  ((previous :: input.map some).zip input).map fun (p, c) =>
    (if p = none ∨ p = some '\n' then ['>', ' '] else []) ++ [c]

private def prefixAfter (previous : Option Char) (input : List Char) : List Char :=
  (prefixPieces previous input).flatten

private theorem prefixAfter_spec (input : String) :
    prefix_lines input (String.ofList (prefixAfter none input.toList)) := by
  unfold prefix_lines
  rw [String.toList_ofList]
  refine ⟨prefixPieces none input.toList, ?_, rfl, ?_⟩
  · simp [prefixPieces]
  intro position more
  obtain ⟨pos, valid⟩ := position
  change pos < input.toList.length at more
  cases pos with
  | zero =>
    simp [prefixPieces, transform_at_position, prefix_needed, begins_line, has_more_input, more]
    rfl
  | succ pos =>
    by_cases lf : input.toList[pos] = '\n' <;>
      simp [prefixPieces, transform_at_position, prefix_needed, begins_line,
        previous_char_newline, has_more_input, more, lf] <;> rfl

/-- The per-position rules determine the entire output. -/
theorem prefixLines_unique {input left right : String}
    (hLeft : prefix_lines input left) (hRight : prefix_lines input right) : left = right := by
  apply String.toList_injective
  obtain ⟨leftPieces, leftLength, leftOutput, leftAt⟩ := hLeft
  obtain ⟨rightPieces, rightLength, rightOutput, rightAt⟩ := hRight
  have same : leftPieces = rightPieces := by
    apply List.ext_getElem?
    intro pos
    by_cases inBounds : pos < input.toList.length
    · let position : Position input.toList := ⟨pos, Nat.le_of_lt inBounds⟩
      exact (leftAt position inBounds).trans (rightAt position inBounds).symm
    · have leftOutside : leftPieces.length ≤ pos := leftLength ▸ Nat.le_of_not_gt inBounds
      have rightOutside : rightPieces.length ≤ pos := rightLength ▸ Nat.le_of_not_gt inBounds
      rw [List.getElem?_eq_none leftOutside, List.getElem?_eq_none rightOutside]
  rw [leftOutput, rightOutput, same]

theorem prefixLines_exists_unique_proved : prefixLines_exists_unique := by
  intro input
  have correct := prefixAfter_spec input
  exact ⟨String.ofList (prefixAfter none input.toList), correct, fun _ otherCorrect => prefixLines_unique otherCorrect correct⟩

private theorem prefixAfter_cons (p : Option Char) (c : Char) (more : List Char) :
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

private theorem fold_correct (p : Option Char) (out : String) (text : List Char) :
    let result := text.foldl prefixStep (atLineStart p, out)
    result.1 = atLineStart (lastAfter p text) ∧
      result.2.toList = out.toList ++ prefixAfter p text := by
  induction text generalizing p out with
  | nil => simp [prefixAfter, prefixPieces, lastAfter]
  | cons c more ih =>
    have next : (c == '\n') = atLineStart (some c) := by
      apply Bool.eq_iff_iff.mpr
      simp [atLineStart]
    simp only [List.foldl_cons, prefixStep, next]
    simpa only [lastAfter, prefixAfter_cons, step_text, List.append_assoc] using
      ih (some c) ((cond (atLineStart p) (String.append out "> ") out).push c)

private theorem prefixChunk_correct (p : Option Char) (chunk : String) :
    (prefixChunk (atLineStart p) chunk).1 = atLineStart (lastAfter p chunk.toList) ∧
      (prefixChunk (atLineStart p) chunk).2.toList = prefixAfter p chunk.toList := by
  simpa [prefixChunk, String.foldl_eq_foldl_toList] using fold_correct p "" chunk.toList

private theorem prefixAfter_append (p : Option Char) (a b : List Char) :
    prefixAfter p (a ++ b) = prefixAfter p a ++ prefixAfter (lastAfter p a) b := by
  induction a generalizing p with
  | nil => simp [prefixAfter, prefixPieces, lastAfter]
  | cons c more ih =>
    simp [prefixAfter_cons, lastAfter, ih, List.append_assoc]

/-- Thread the prefix state over the chunks already processed. -/
private def consume (state : Bool) : List String → Bool × List String
  | [] => (state, [])
  | chunk :: more =>
    let result := prefixChunk state chunk
    let (state', writes) := consume result.1 more
    (state', result.2 :: writes)

private theorem consume_snoc (state : Bool) (seen : List String) (chunk : String) :
    consume state (seen ++ [chunk]) =
      let (state', writes) := consume state seen
      let result := prefixChunk state' chunk
      (result.1, writes ++ [result.2]) := by
  induction seen generalizing state with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append, consume, ih]

private theorem consume_correct (p : Option Char) (chunks : List String) :
    (String.join (consume (atLineStart p) chunks).2).toList =
      prefixAfter p (String.join chunks).toList := by
  induction chunks generalizing p with
  | nil => simp [consume, prefixAfter, prefixPieces]
  | cons chunk more ih =>
    have ⟨state, text⟩ := prefixChunk_correct p chunk
    change (String.join ((prefixChunk (atLineStart p) chunk).2 ::
      (consume (prefixChunk (atLineStart p) chunk).1 more).2)).toList = _
    simp only [String.join_cons, String.toList_append, prefixAfter_append]
    rw [state, text, ih]

private theorem chunks_correct (chunks : List String) :
    prefix_lines (String.join chunks) (String.join (consume true chunks).2) := by
  have equal : String.join (consume true chunks).2 =
      String.ofList (prefixAfter none (String.join chunks).toList) := by
    apply String.toList_injective
    exact (consume_correct none chunks).trans (String.toList_ofList).symm
  rw [equal]
  exact prefixAfter_spec _

private def reading (remaining : List String) (state : Bool)
    (completed pending : List String) (trace : List Event) : Runtime Bool :=
  { remainingInput := remaining, inputPhase := .reading,
    eventHandler := some (state, transition), outputPhase := .accepting,
    outputQueue := pending.map OutputOperation.write, completedWrites := completed,
    trace := trace }

private def closing (state : Bool) (completed pending : List String)
    (trace : List Event) : Runtime Bool :=
  { remainingInput := [], inputPhase := .closed, eventHandler := some (state, transition),
    outputPhase := .closing, outputQueue := pending.map OutputOperation.write ++ [.close],
    completedWrites := completed, trace := trace }

private def finished (state : Bool) (completed : List String) (trace : List Event) :
    Runtime Bool :=
  { remainingInput := [], inputPhase := .closed, eventHandler := some (state, transition),
    outputPhase := .closed, completedWrites := completed, trace := trace }

private inductive Valid (chunks : List String) : Runtime Bool → Prop
  | start : Valid chunks (NodeModel.start main chunks)
  | reading (seen remaining completed pending : List String) (trace : List Event)
      (input : seen ++ remaining = chunks)
      (writes : completed ++ pending = (consume true seen).2)
      (submission : submissions trace = (completed ++ pending).map OutputOperation.write) :
      Valid chunks (LinePrefixJS.reading remaining (consume true seen).1 completed pending trace)
  | closing (completed pending : List String) (trace : List Event)
      (writes : completed ++ pending = (consume true chunks).2)
      (submission : submissions trace = (completed ++ pending).map OutputOperation.write ++ [.close]) :
      Valid chunks (LinePrefixJS.closing (consume true chunks).1 completed pending trace)
  | finished (completed : List String) (trace : List Event)
      (writes : completed = (consume true chunks).2)
      (submission : submissions trace = completed.map OutputOperation.write ++ [.close]) :
      Valid chunks (LinePrefixJS.finished (consume true chunks).1 completed trace)

private theorem start_step (chunks : List String) :
    step (NodeModel.start main chunks) .runMain =
      .ok (reading chunks true [] [] [.mainCompleted]) := rfl

private theorem deliver_step (chunk : String) (remaining : List String) (state : Bool)
    (completed pending : List String) (trace : List Event) :
    let result := prefixChunk state chunk
    step (reading (chunk :: remaining) state completed pending trace) .deliverChunk =
      .ok (reading remaining result.1 completed (pending ++ [result.2])
        (trace ++ [.dataDelivered chunk, .writeSubmitted result.2])) := by
  dsimp only
  rw [show trace ++ [.dataDelivered chunk, .writeSubmitted (prefixChunk state chunk).2] =
    (trace ++ [.dataDelivered chunk]) ++ [.writeSubmitted (prefixChunk state chunk).2] by
      simp [List.append_assoc]]
  unfold reading
  rw [List.map_append]
  rfl

private theorem close_input_step (state : Bool) (completed pending : List String)
    (trace : List Event) :
    step (reading [] state completed pending trace) .closeInput =
      .ok (closing state completed pending
        (trace ++ [.inputClosed, .outputCloseRequested])) := by
  rw [show trace ++ [.inputClosed, .outputCloseRequested] =
    (trace ++ [.inputClosed]) ++ [.outputCloseRequested] by simp [List.append_assoc]]
  rfl

private theorem write_while_reading_step (remaining : List String) (state : Bool)
    (completed : List String) (head : String) (tail : List String) (trace : List Event) :
    step (reading remaining state completed (head :: tail) trace) .completeOutput =
      .ok (reading remaining state (completed ++ [head]) tail
        (trace ++ [.writeCompleted head])) := rfl

private theorem write_while_closing_step (state : Bool) (completed : List String)
    (head : String) (tail : List String) (trace : List Event) :
    step (closing state completed (head :: tail) trace) .completeOutput =
      .ok (closing state (completed ++ [head]) tail (trace ++ [.writeCompleted head])) := rfl

private theorem close_output_step (state : Bool) (completed : List String)
    (trace : List Event) :
    step (closing state completed [] trace) .completeOutput =
      .ok (finished state completed (trace ++ [.outputClosed])) := rfl

private theorem submissions_append (a b : List Event) :
    submissions (a ++ b) = submissions a ++ submissions b :=
  List.filterMap_append

private theorem valid_step {chunks : List String} {before after : Runtime Bool} {event : Step}
    (valid : Valid chunks before) (advance : step before event = .ok after) :
    Valid chunks after := by
  cases valid with
  | start =>
    cases event
    · rw [start_step, Except.ok.injEq] at advance
      subst after
      exact .reading [] chunks [] [] [.mainCompleted] rfl rfl rfl
    all_goals cases advance
  | reading seen remaining completed pending trace input writes submission =>
    cases event with
    | runMain => cases advance
    | deliverChunk =>
      cases remaining with
      | nil => cases advance
      | cons chunk more =>
        rw [deliver_step, Except.ok.injEq] at advance
        subst after
        have state : (consume true (seen ++ [chunk])).1 =
            (prefixChunk (consume true seen).1 chunk).1 := by
          simp [consume_snoc]
        rw [← state]
        refine .reading (seen ++ [chunk]) more completed
          (pending ++ [(prefixChunk (consume true seen).1 chunk).2]) _ ?_ ?_ ?_
        · simpa [List.append_assoc] using input
        · simp [consume_snoc, List.append_assoc, ← writes]
        · simp only [submissions_append, submission, List.map_append, List.append_assoc]
          rfl
    | closeInput =>
      cases remaining with
      | cons => cases advance
      | nil =>
        simp only [List.append_nil] at input
        subst seen
        rw [close_input_step, Except.ok.injEq] at advance
        subst after
        exact .closing completed pending _ writes (by rw [submissions_append, submission]; rfl)
    | completeOutput =>
      cases pending with
      | nil => cases advance
      | cons head tail =>
        rw [write_while_reading_step, Except.ok.injEq] at advance
        subst after
        exact .reading seen remaining (completed ++ [head]) tail _ input
          (by simpa [List.append_assoc] using writes)
          (by simpa [submissions, List.append_assoc] using submission)
  | closing completed pending trace writes submission =>
    cases event with
    | runMain | deliverChunk | closeInput => cases advance
    | completeOutput =>
      cases pending with
      | nil =>
        rw [close_output_step, Except.ok.injEq] at advance
        subst after
        exact .finished completed _ (by simpa using writes)
          (by simpa [submissions] using submission)
      | cons head tail =>
        rw [write_while_closing_step, Except.ok.injEq] at advance
        subst after
        exact .closing (completed ++ [head]) tail _
          (by simpa [List.append_assoc] using writes)
          (by simpa [submissions, List.append_assoc] using submission)
  | finished =>
    cases event <;> cases advance

private theorem valid_runFrom {chunks : List String} {before after : Runtime Bool}
    (script : List Step) (valid : Valid chunks before)
    (run : runFrom before script = .ok after) : Valid chunks after := by
  induction script generalizing before with
  | nil =>
    cases run
    exact valid
  | cons event more ih =>
    cases advance : step before event with
    | error message => simp [runFrom, advance] at run
    | ok next =>
      exact ih (valid_step valid advance) (by simpa [runFrom, advance] using run)

private theorem valid_run {chunks : List String} {script : List Step} {runtime : Runtime Bool}
    (run : NodeModel.run main chunks script = .ok runtime) : Valid chunks runtime :=
  valid_runFrom script .start run

private theorem emissions_join (D : UTF8_Streaming_Decoder) (state : D.State)
    (buffers : List ByteArray) :
    String.join (emissions D state buffers) =
      let (text, next) := (feed D buffers).run state
      text ++ D.decode_done next := by
  induction buffers generalizing state with
  | nil => simp [emissions, show (feed D []).run state = ("", state) from rfl]
  | cons buffer more ih =>
    cases h : D.decode_buffer state buffer with
    | mk text next =>
      simp only [emissions, h, String.join_cons, ih, Utf8SpecCheck.feed_cons]
      cases (feed D more).run next
      simp [String.append_assoc]

private theorem encodes_char (c : Char) : encodes ((encoding c.val).getD []) c.val := by
  refine ⟨(Utf8Pure.is_unicode_scalar_matches_char_proved c.val).2 c.valid, ?_⟩
  have h : c.toNat < 0x200000 := by
    have valid := c.valid
    simp only [UInt32.isValidChar] at valid
    change c.val.toNat < _
    omega
  by_cases one : c.toNat < 0x80
  · simp [encoding, Option.orElse, Utf8SpecCheck.one_shape, one]
  by_cases two : c.toNat < 0x800
  · simp [encoding, Option.orElse, Utf8SpecCheck.one_shape, one, Utf8SpecCheck.two_shape, two]
  by_cases three : c.toNat < 0x10000
  · simp [encoding, Option.orElse, Utf8SpecCheck.one_shape, one, Utf8SpecCheck.two_shape, two,
      Utf8SpecCheck.three_shape, three]
  · simp [encoding, Option.orElse, Utf8SpecCheck.one_shape, one, Utf8SpecCheck.two_shape, two,
      Utf8SpecCheck.three_shape, three, Utf8SpecCheck.four_shape, h]

theorem encodeText_valid (text : String) : encodes_text text.toList (encodeText text) := by
  unfold encodeText
  induction text.toList with
  | nil => rfl
  | cons c more ih =>
    exact ⟨_, _, rfl, encodes_char c, ih⟩

private theorem encodeText_chunks (chunks : List String) :
    (chunks.map encodeText).flatten = encodeText (String.join chunks) := by
  induction chunks with
  | nil => rfl
  | cons chunk more ih =>
    simp only [List.map_cons, List.flatten_cons, String.join_cons, encodeText,
      String.toList_append, List.flatMap_append] at ih ⊢
    rw [ih]


private theorem output_correct (D : UTF8_Streaming_Decoder)
    (node : node_v26_utf8_streaming_decoder D)
    (bytes : List UInt8) (buffers : List ByteArray) (chunks writes : List String)
    (partition : (buffers.map ByteArray.toList).flatten = bytes)
    (delivery : String.join chunks = String.join (emissions D D.start_state buffers))
    (correct : prefix_lines (String.join chunks) (String.join writes)) :
    (∃ decodedText : String, decodes_utf8 bytes decodedText) ∧
    ∀ decodedText : String, decodes_utf8 bytes decodedText →
      prefix_lines decodedText (String.join writes) ∧
      (writes.map encodeText).flatten = encodeText (String.join writes) ∧
      encodes_text (String.join writes).toList (writes.map encodeText).flatten := by
  have decodedByNode :
      decodes_utf8 bytes (String.join (emissions D D.start_state buffers)) := by
    rw [emissions_join]
    change decodes_utf8 bytes (run_decoder D buffers)
    have inputPartition : bytes.toByteArray.toList = (buffers.map ByteArray.toList).flatten :=
      (Utf8SpecCheck.toByteArray_toList bytes).trans partition.symm
    simpa only [Utf8SpecCheck.toByteArray_toList] using
      node.1 bytes.toByteArray buffers inputPartition
  refine ⟨⟨_, decodedByNode⟩, ?_⟩
  intro decodedText inputDecodes
  have sameText : String.join (emissions D D.start_state buffers) = decodedText :=
    String.toList_injective
      ((Utf8Pure.exactly_one_decoding_proved bytes).unique decodedByNode inputDecodes)
  rw [delivery, sameText] at correct
  have outputBytes := encodeText_chunks writes
  exact ⟨correct, outputBytes, outputBytes ▸ encodeText_valid _⟩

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
        encodes_text (String.join writes).toList (writes.map encodeText).flatten := by
  have correct := output_correct D node bytes buffers chunks (consume true chunks).2
    partition delivery (chunks_correct chunks)
  cases valid_run run with
  | start => cases requested
  | reading seen remaining completed pending trace input writes submission =>
    change .close ∈ submissions trace at requested
    rw [submission] at requested
    simp at requested
  | closing completed pending trace writes submission =>
    exact ⟨rfl, rfl, _, submission.trans (by rw [writes]), correct⟩
  | finished completed trace writes submission =>
    exact ⟨rfl, rfl, _, submission.trans (by rw [writes]), correct⟩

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
      encodes_text runtime.output.toList (runtime.completedWrites.map encodeText).flatten := by
  cases valid_run run with
  | start => cases idle
  | reading => cases idle
  | closing _ pending _ _ _ =>
    cases pending <;> cases idle
  | finished completed trace writes submission =>
    refine ⟨rfl, submission, ?_⟩
    exact output_correct D node bytes buffers chunks completed partition delivery
      (writes ▸ chunks_correct chunks)

private theorem finish_closing (state : Bool) (completed pending : List String)
    (trace : List Event) :
    ∃ script final, runFrom (closing state completed pending trace) script = .ok final ∧
      final.hasOutstandingWork = false := by
  induction pending generalizing completed trace with
  | nil =>
    refine ⟨[.completeOutput], finished state completed (trace ++ [.outputClosed]), ?_, rfl⟩
    simp only [runFrom, close_output_step]
  | cons head tail ih =>
    obtain ⟨script, final, run, idle⟩ := ih (completed ++ [head]) (trace ++ [.writeCompleted head])
    exact ⟨.completeOutput :: script, final,
      by simpa only [runFrom, write_while_closing_step] using run, idle⟩

private theorem finish_reading (remaining : List String) (state : Bool)
    (completed pending : List String) (trace : List Event) :
    ∃ script final, runFrom (reading remaining state completed pending trace) script = .ok final ∧
      final.hasOutstandingWork = false := by
  induction remaining generalizing state pending trace with
  | nil =>
    obtain ⟨script, final, run, idle⟩ :=
      finish_closing state completed pending (trace ++ [.inputClosed, .outputCloseRequested])
    exact ⟨.closeInput :: script, final, by simpa only [runFrom, close_input_step] using run, idle⟩
  | cons chunk rest ih =>
    let result := prefixChunk state chunk
    obtain ⟨script, final, run, idle⟩ := ih result.1 (pending ++ [result.2])
      (trace ++ [.dataDelivered chunk, .writeSubmitted result.2])
    exact ⟨.deliverChunk :: script, final, by simpa only [runFrom, deliver_step] using run, idle⟩

/-- Every valid finite execution prefix can be extended to a finished run. -/
theorem can_finish (chunks : List String) (script : List Step) (runtime : Runtime Bool)
    (run : NodeModel.run main chunks script = .ok runtime) :
    ∃ suffix final, runFrom runtime suffix = .ok final ∧ final.hasOutstandingWork = false := by
  cases valid_run run with
  | start =>
    obtain ⟨suffix, final, run, idle⟩ := finish_reading chunks true [] [] [.mainCompleted]
    exact ⟨.runMain :: suffix, final, by simpa only [runFrom, start_step] using run, idle⟩
  | reading => exact finish_reading _ _ _ _ _
  | closing => exact finish_closing _ _ _ _
  | finished => exact ⟨[], _, rfl, rfl⟩

end LinePrefixJS
