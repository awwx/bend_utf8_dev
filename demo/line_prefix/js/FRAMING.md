# Translating a Lean streaming line prefix program to JavaScript

Define a small subset of Lean that can express a streaming line prefix
transform and be translated mechanically into JavaScript. Prove the
transform correct in Lean, then run the translated code in Node. The
resulting program reads UTF-8 from `in.txt` and writes UTF-8 to `out.txt`,
with the file contents specified by the line-prefix laws under the
demo's successful I/O assumptions. The generated handler can use a
different algorithm and write different chunk sizes.
The hand-written `line_prefix.mjs` is an example implementation.

The action model and the end-to-end proof are framed in
[ACTION_FRAMING.md](ACTION_FRAMING.md).

## Required text transformation

Define a Lean relation between a whole input text and its expected
whole output. Text consists of Unicode scalar values. For each input
scalar in order, emit `> ` before it if it is the first scalar or its
predecessor is U+000A (LF). Emit the scalar itself unchanged. These rules
determine all output. The relation specifies one piece per input scalar,
in order, independently of streaming state, JavaScript string
representation, and chunk boundaries.
[Original transformation specification](../../../line_prefix_wasm/FRAMING.md#required-text-transformation)

Empty input produces empty output. An LF at the start of input or
immediately after another LF receives a prefix. A trailing LF produces
no additional prefix at end of input. CR is ordinary text, including in
CRLF. Preserve all input scalars, including supplementary characters,
with no normalization.

## Lean program and Node runtime

Express the stream program as a Lean `Action`. The entry point opens the
UTF-8 streams and registers an initial state and a transition. The
transition receives an event and the current state, submits writes or an
output close request, and returns the state to use for the next event.
The program preserves the information needed to continue a line across
callbacks. A data event may produce any number of writes.

Translate the entry point and its dependencies. The JavaScript runtime
implements the stream operations using Node, passes decoded chunks and
input closure to the translated transition, and saves the returned state.
Lean models execution, delivery, queued writes, and closure without real
I/O. The model receives decoded strings and an explicit script to
determine the order of allowed environment steps.

## Decoding and correctness

Let the input be any finite byte sequence, including empty files and
files containing malformed UTF-8. Allow any ordered partition into
nonempty raw buffers whose concatenation is the input. Valid UTF-8
sequences and malformed sequences can cross raw buffer boundaries.

Model decoding with a `UTF8_Streaming_Decoder` satisfying `node_v26_utf8_streaming_decoder`.
Apply `decode_buffer` to the raw buffers in order, threading its state,
and include the text returned by `decode_done` at end of input. Derive
that the concatenated decoder emissions satisfy the independent
`decodes` relation for the input bytes. The
`UTF8_Streaming_Decoder.correct` clause of `node_v26_utf8_streaming_decoder`
gives this property for arbitrary bytes. This characterization expresses
our understanding of Node's decoder, including
the replacement of each maximal subpart of an ill-formed sequence with
U+FFFD. The stream adapter delivers the decoded text in order and at
complete-scalar boundaries, including any text from finalization. The
streaming proof also permits splitting or coalescing emissions at scalar
boundaries and omitting or inserting empty deliveries. [Lean decoder laws](../../../lean/spec/UTF8_Spec.lean)

Prove that for every finite sequence of delivered text chunks, threading
the Lean handler through the chunks produces output whose concatenation
satisfies the whole-text line prefix relation for the concatenated input.
The state invariant should connect the next delivery to the last scalar
already processed, or to the beginning of input. Combine the streaming
theorem with the decoder laws to connect the handler's result to the
original bytes for every allowed raw buffer partition.

Relate each delivered JavaScript value to its Lean text and each emitted
value to the text passed to Node's writer. If using UTF-16, account for
surrogate pairs and show that each individual write represents complete
scalars. Encoding two isolated surrogate halves in separate writes can
change the output bytes even when the concatenated code units are
correct.

Model the call to `output.close()` after the handler has processed every
delivery, including any text from decoder finalization. Prove that at
this call, the concatenation of all text submitted for writing satisfies
the whole-text line prefix relation for the specified decoding of the
input file. Under the UTF-8 writer contract, the bytes for those writes
in order equal the UTF-8 encoding of the specified output. The theorem
covers all writes submitted by the time of the call, whether they have
already flushed or are still queued. Actual flushing and file closure
follow from the Node I/O contract. The runtime ignores backpressure and assumes
accepted writes can finish. In the pure model, prove that a reachable
state with no outstanding work has closed the output and completed the
correct writes in order. Prove that every valid finite execution can
be extended to such a state.

## Lean subset and translation

Limit the subset to the constructs needed to express the program and its
dependencies. Document which forms the translator accepts, how each
maps to JavaScript, and which reachable definitions or primitives have
explicit mappings. The translator may inspect elaborated declarations
using Lean reflection. Proofs and specifications may use ordinary Lean.
The restrictions apply to the executable definitions being translated.

Reject unsupported forms statically with a diagnostic that identifies
the offending construct or definition. When a Lean feature complicates
translation, first try expressing the handler with simpler supported
forms. Translation rules should apply to the accepted constructs in
general, so changing the Lean handler within the subset changes the
generated JavaScript through the same rules.

Choose Lean types and JavaScript representations together. For example,
a `JS_String` may model a JavaScript string as a sequence of `UInt16`
code units, with a proved relation to the scalar-level specification.
If the program uses exact integers represented by JavaScript `Number`,
a type such as `SafeInt` can require that construction and arithmetic
results stay within `±(2^53 − 1)`. Use proofs for the bounds of the
operations involved, including intermediate results evaluated as
`Number`. JavaScript `BigInt` is also available when its operations
match the chosen Lean representation. These types are options. The demo
only needs the types its implementation uses.

Target a recent Node release. Use JavaScript libraries when they provide
the semantics needed by a mapping, such as persistent collections if
the implementation needs them. A formatter can handle presentation of
the generated code. Document the representations, primitive semantics,
and any size limits relevant to producing and writing complete strings.

## Trusted boundary and deliverables

The Lean proofs establish the correctness of the submitted program
at the close request and at exit under the decoder and stream assumptions.
Applying those results to the runnable program trusts the
Lean-to-JavaScript translator, the stated JavaScript semantics, any
JavaScript libraries used, and the Node wrapper and APIs for delivery,
encoding, and successful I/O. A formatter applied to the runnable output
must preserve its behavior. The demo assumes a fixed input, a separate
output, and sufficient resources for successful I/O.

Provide the reviewable whole-text relation, the Lean program and checked
proofs, the documented subset and translator, and a runnable Node program
built from the same Lean definition used in the proof. Include commands
to check the proofs, regenerate the JavaScript, and run the program.
Exercise the generated program against explicit expected bytes
for empty input, consecutive and trailing LFs, CRLF,
supplementary characters, and malformed input. Include malformed
sequences near LF and a truncated sequence at end of input to exercise
replacement text emitted at finalization. Exercise raw byte splits inside
valid and malformed sequences and text splits immediately after LF.
