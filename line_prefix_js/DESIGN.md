# Design for translating the Lean line-prefix program to JavaScript

The submitted Lean program uses `NodeModel.Action` to open the streams,
register its event transition, and submit writes and closure. The same
`main` is checked against the reviewed model and translated from its
elaborated Lean definitions. A handwritten JavaScript runtime bridges
the translated actions to Node streams. `../demo/line_prefix/Spec.lean`
gives the independent text specification.

## Text representation

The line-prefix and streaming decoder specifications use Lean `String`.
A Lean `Char` is a Unicode scalar and `String.toList` exposes a Lean
string as a list of those scalars. JavaScript stores strings as UTF-16
code units. On a well-formed JavaScript string, `for...of` yields one
string per scalar, keeping both code units of a supplementary scalar
together. A Lean string and a JavaScript string correspond when the
JavaScript string is the UTF-16 encoding of `s.toList`. A Lean `Char`
corresponds to a JavaScript string encoding exactly that scalar. The
decoder delivers complete scalars even for malformed UTF-8, where the
specified replacement character U+FFFD is itself a scalar.
[Lean string reference](https://lean-lang.org/doc/reference/latest/Basic-Types/Strings/),
[ECMAScript string iteration](https://tc39.es/ecma262/multipage/text-processing.html#sec-string.prototype-@@iterator),
[Lean decoder laws](../lean/spec/UTF8_Spec.lean)

| Representation | Fit for this handler |
| --- | --- |
| Lean `String` and `Char` | Keeps the Node boundary in native strings. The supported operations have scalar-level semantics, and Lean supplies lemmas relating them to lists. |
| `List Char` in the executable handler | Gives direct list induction. A direct translation to JavaScript arrays or lists would materialize the input scalars and need an output string conversion. The native string fold already exposes the same induction in the proof. |
| `List UInt16` or `Array UInt16` | Fits JavaScript code-unit operations. It requires reasoning about surrogate pairing in the transformation and write boundaries. This is useful for algorithms that need code-unit indexing, as in the Wasm demo. |

Use scalar iteration, concatenation, and equality of single scalars. The
translator rejects Lean string length, positions, and UTF-8 byte access.
For example, `"😀\n"` has two Lean characters, five UTF-8 bytes, and
three JavaScript code units. The JavaScript iterator yields `😀` and LF.
[Lean 4.35 string iteration lemmas](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/String/Lemmas/Iterate.lean),
[Wasm UTF-16 model](../line_prefix_wasm/Utf16.lean)

## Executable program

The state says whether the next scalar begins a line. `main` opens
the UTF-8 streams and registers `transition` with state `true`. On
`data`, the transition folds over the chunk, submits the transformed
text, and returns the new flag. On input close, it requests output
close and returns its current state. A chunk boundary leaves the flag
intact. Each write contains complete scalars. The model and correctness
statements allow any number of writes per data event.

The fold uses a fresh output accumulator for each chunk. Each step
conditionally appends the prefix, appends the scalar, and sets the state
according to whether that scalar was LF. The emitter lowers the fold to
a JavaScript `for...of` loop with a local accumulator. This avoids
recursion over a delivery on the JavaScript stack.

## Lean subset and emitter

Translate directly from the elaborated Lean `Expr` bodies of the
definitions used in the proof. At this stage Lean has already resolved
notation, overloads, and instances, and `String.foldl` is still visible
as a call the translator can lower to a loop.

Pin Lean 4.35.0 to match `lean/spec`. Implement the translator as a Lean
command in a build module that imports the executable declarations.
Resolve `main : Action Bool Unit` by name, obtain its body with
`getConstInfoDefn`, and visit reachable definitions. Validate the
types and application shapes as the visitor lowers each body. Stop at
the supported primitives. Assign JavaScript identifiers deterministically
from resolved Lean declarations and local binders. Emit an ESM module
exporting a function from the runtime operations to the translated
program action.
[Lean elaborator reference](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Elaborators/),
[Lean 4.35 environment API](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/MonadEnv.lean)

| Accepted form | JavaScript lowering |
| --- | --- |
| `Bool` constants and `cond` at the used type | Boolean literals and a conditional expression |
| `String` literals and `Char.ofNat` applied to a Unicode scalar literal | Quoted string literals with escapes serialized from the Lean values |
| The standard `BEq Char` instance | `===` on single-scalar strings |
| `Prod Bool String`, constructor and projections | Two-element array and fixed field access |
| Function parameters, value lets, and calls to checked nonrecursive definitions | Curried JavaScript functions, local bindings, and calls |
| `Unit` | `undefined` |
| `Bind.bind` and `Pure.pure` with the `Action Bool` instance and the supported result types | Runtime action sequencing and value return |
| `NodeModel` operations to open, register, write, and close | Calls to the corresponding JavaScript runtime operations |
| A match on `ProgramEvent` returning `Action Bool Bool` | Unfold the elaborated matcher to the event recursor and dispatch on the runtime event tag |
| `String.append` and `String.push` | String concatenation |
| `String.foldl` instantiated at `Bool × String`, with a named, checked step function | A loop calling the translated step on each scalar in order |

Match the fully elaborated constants and their expected arguments. In
particular, inspect the resolved `BEq` instance before mapping equality.
A custom character equality instance could give different results. In
Lean 4.35 the ordinary character expression `c == '\n'` uses
`BEq.beq` with `instBEqOfDecidableEq` and `instDecidableEqChar`. Accept
character literal values only where the checked `Char.ofNat` form occurs.
Its numeral stays at translation time. Reject other constants, type
instantiations, and shapes with a diagnostic naming the definition and
the unsupported construct. Proof modules can use ordinary Lean.

## Node runtime and size bounds

`runtime.mjs` represents an action as a function of the stream context.
`bind` runs the first action and passes its result to the continuation.
The generated program determines the paths, action order, transition,
and initial state. The runtime opens the streams with UTF-8 encoding,
registers the Node callbacks, passes the current state and event to the
transition, then saves the resulting state. Node drives delivery and
exit. On the generated close action the runtime calls `output.close()`.
A write returning `false` still submits its text. Under the successful
I/O contract, the output stream flushes accepted writes in order. In
Node 26.13.1, `WriteStream.close()` initiates this by calling `end()`.
[Encoded reads](https://nodejs.org/download/release/v26.13.1/docs/api/stream.html#readablesetencodingencoding),
[Decoder finalization](https://nodejs.org/download/release/v26.13.1/docs/api/string_decoder.html),
[Write stream implementation](https://github.com/nodejs/node/blob/v26.13.1/lib/internal/fs/streams.js)

For this Node version and stream setup, the file stream reads at most
64 KiB at a time and flowing mode delivers one decoder emission at a
time. UTF-8 decoding can carry up to three bytes from an earlier read
and produces at most one UTF-16 code unit per byte consumed, including
replacement text. This bounds a delivery by 65,539 code units. The
handler adds at most two units per input scalar, so its intermediate
strings and its output are at most 196,617 code units. These bounds keep
each write well within the runtime limits. The Lean proof works for
arbitrary finite chunks.
[Node 26.13.1 file streams](https://github.com/nodejs/node/blob/v26.13.1/lib/internal/fs/streams.js),
[Node 26.13.1 readable streams](https://github.com/nodejs/node/blob/v26.13.1/lib/internal/streams/readable.js),
[Node string size limit](https://nodejs.org/download/release/v26.13.1/docs/api/buffer.html#bufferconstantsmax_string_length),
[Node buffer size limit](https://nodejs.org/download/release/v26.13.1/docs/api/buffer.html#bufferconstantsmax_length)

## Proof design

1. **Whole text.** Define `prefix_lines input output` on `String` and
   apply the positional rules to the underlying lists of Unicode scalars.
   A position needs a prefix if it begins a line and has a following
   scalar. The output consists of one piece per input scalar, in order.
   Each piece contains its scalar and exactly the required prefix.
   Prove that these rules determine a unique output.
   [Text specification](../demo/line_prefix/Spec.lean)
2. **Chunks.** Rewrite the handler's string fold with
   `String.foldl_eq_foldl_toList`. Prove the fold invariant by list
   induction using `String.toList_append` and `String.toList_push`.
   The invariant relates the accumulator to the transformed text through
   the last processed position and the Boolean to the actual predecessor
   of the next scalar. Derive the result for an arbitrary sequence of
   delivered chunks from the initial state, including empty chunks.
   Pairing each scalar with its predecessor constructs the pieces
   that witness `prefix_lines`.
3. **Decoded input.** Replay `decode_buffer` over an arbitrary ordered
   partition, then append `decode_done`. Show that joining these
   emissions agrees with `run_decoder D buffers`, and use the
   `UTF8_Streaming_Decoder.correct` conjunct of
   `node_v26_utf8_streaming_decoder` to obtain `decodes_utf8 bytes text`.
   Use the uniqueness from `exactly_one_decoding_proved` to identify the
   input text with any text satisfying the independent decoding law.
   The delivery contract preserves that concatenation and complete scalar
   boundaries. Lean's own lossy decoder is outside this argument. The
   repository's decoder laws document a difference in its handling of
   malformed input.
   [Decoder specification](../lean/spec/UTF8_Spec.lean),
   [Checked decoder lemmas](../lean/spec/derived/UTF8_Solution.lean)
4. **Runtime invariant.** For every successful script, track the prefix
   of deliveries consumed, the corresponding program state, and the
   submitted writes. In the model the completed writes and queued
   writes form that sequence in order. The trace records when close
   was requested. Input close can precede completion of any queued
   writes. Output close completes after all of them.
5. **Close and exit.** At the close request, combine the runtime
   invariant and chunk theorem with the decoder law to identify the
   required text, then use UTF-8 encoding composition for the writes.
   At exit the runtime has no outstanding work and its completed
   output satisfies the same byte-level conditions.
6. **Progress.** From any reachable snapshot, run setup if still
   pending, deliver the remaining chunks, close input, and drain the
   output queue. This builds a finite continuation ending with no
   outstanding work.

The proof applies to the JavaScript executable through the trusted
emitter, the runtime adapter, the representations, and the Node
contracts for decoding and successful stream operations. Assume a
fixed input, a separate output, and sufficient resources.

## Implementation checks

`check` runs the comparator. `check.sh` builds the Lean modules,
audits proof axioms, regenerates the JavaScript, and exercises its
behavior. Expected bytes are derived from the text and decoding laws.
Tests cover raw partitions of short fixtures, empty deliveries,
malformed UTF-8 near LF, EOF truncation, CRLF, supplementary scalars,
and LF-heavy chunks. Real-file tests check the accumulated submissions
at `output.close()` and read the file after Node exits.
