# Design for translating the Lean line prefix handler to JavaScript

Use Lean `String` and `Char` in the executable handler and native strings
in the generated JavaScript. The handler folds over Unicode scalar values
and carries one Boolean between chunks. Translate its elaborated Lean
definitions with a small, typed set of lowering rules. A Node wrapper owns
the streams and calls the generated handler. The Lean theorem checks the
ordered output at the call to `output.close()` for all finite input byte
sequences, including malformed UTF-8, under the decoder and stream
contracts. [Framing](FRAMING.md)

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
[Lean decoder laws](../lean/spec/Utf8Laws.lean)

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

## Executable handler

The state says whether the next scalar begins a line. Initialize it to
`true`. Each chunk starts a fresh output accumulator. For each scalar,
conditionally append the prefix, append the scalar, and set the state
according to whether that scalar was LF. The state survives empty chunks,
and end of input adds no text. This executable shape compiled and ran in
the design experiments.

```lean
def initial : Bool := true

def step (acc : Bool × String) (c : Char) : Bool × String :=
  (c == '\n', (cond acc.1 (String.append acc.2 "> ") acc.2).push c)

def handle (atLineStart : Bool) (chunk : String) : Bool × String :=
  chunk.foldl step (atLineStart, "")
```

Lower the fold to a JavaScript `for...of` loop with a local accumulator.
This avoids recursive JavaScript calls across a chunk. Represent the
product as a two-element array used as a value. String concatenation uses
`+`. The scalar fold needs no JavaScript libraries or translated integer
arithmetic.

## Lean subset and emitter

Translate directly from the elaborated Lean `Expr` bodies of the
definitions used in the proof. At this stage Lean has already resolved
notation, overloads, and instances, and `String.foldl` is still visible
as a call the translator can lower to a loop.

Pin Lean 4.35.0 to match `lean/spec`. Implement the translator as a Lean
command in a build module that imports the executable declarations.
Resolve the two exports by name, obtain their bodies with
`getConstInfoDefn`, and visit reachable handler definitions. Validate the
types and application shapes as the visitor lowers each body. Stop at
the supported primitives. Assign JavaScript identifiers deterministically
from resolved Lean declarations and local binders. Emit an ESM module
with the two entry points and the fold implementation.
[Lean elaborator reference](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Elaborators/),
[Lean 4.35 environment API](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/MonadEnv.lean)

| Accepted form | JavaScript lowering |
| --- | --- |
| `Bool` constants and `cond` at the used type | Boolean literals and a conditional expression |
| `String` literals and `Char.ofNat` applied to a Unicode scalar literal | Quoted string literals with escapes serialized from the Lean values |
| The standard `BEq Char` instance | `===` on single-scalar strings |
| `Prod Bool String`, constructor and projections | Two-element array and fixed field access |
| Function parameters and calls to checked nonrecursive definitions | Curried JavaScript functions, local references, and calls |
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

## Node wrapper and size bounds

Use the same stream setup as the reference program. Open `in.txt` and
`out.txt` with UTF-8 encoding and pass each `data` string directly to
the generated handler. The wrapper threads the returned Boolean and
submits each handler result for writing in order. On normal input
`close`, it calls `output.close()` once. A write returning `false` still
submits the text. Under the successful I/O contract, the output stream
flushes accepted writes in order. In Node 26.13.1, `WriteStream.close()`
initiates this by calling `end()`.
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
   [Text specification](PrefixLaws.lean)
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
   emissions agrees with `decoded D buffers`, and use the `utf8_decodes`
   conjunct of `node_characterization` to obtain `decodes_string bytes text`.
   Use `decodes_unique_proved` to identify the input text with any text
   satisfying the independent decoding law. The delivery contract
   preserves that concatenation and complete scalar boundaries. Lean's
   own lossy decoder is outside this argument. The repository's decoder
   laws document a difference in its handling of malformed input.
   [Decoder specification](../lean/spec/Utf8Laws.lean),
   [Checked decoder lemmas](../lean/spec/derived/Utf8Check.lean)
4. **Output close.** Model the wrapper by replaying the ordered `data`
   deliveries followed by input `close`. For each `data` event, record
   the submitted string, including an empty result. At input `close`,
   record the call to
   `output.close()` with no added output. The main theorem states that
   at this call, the concatenated writes satisfy `prefix_lines` for the
   specified decoding of the input bytes. Relate each write to its
   scalar sequence and use UTF-8 encoding composition to show the same
   result for the concatenated encoded bytes. Use the existing encoding
   specification to establish valid UTF-8 output. The theorem accounts
   for submitted writes whether already flushed or pending.

Prove the string and chunk facts in Lean. The running program relies on
the stated representation and primitive mappings, the trusted emitter,
and the Node contracts for decoding, event order, acceptance and
flushing. Assume a fixed input, a separate output, and successful I/O.
The model records a close event and its preceding writes. The Node I/O
contract accounts for physical flushing and closure.

## Experiments and implementation checks

The experiments used Lean 4.35.0 and Node 26.13.1 in a temporary
directory. Lean checked the scalar fold, the theorem for arbitrary text
chunks, and its composition with `node_characterization` for the
concatenated write text. Those checks used only Lean's standard axioms.
A prototype command read the elaborated declarations and emitted
runnable JavaScript. Editing the Lean prefix changed the generated
behavior, and a variant using `String.toList` and list reversal failed
translation. The generated handler passed 2,091 raw partitions of
encoded stream fixtures with explicit expected output, a test covering
every Unicode scalar, and real-file runs. Passing Node's deliveries
directly matched the reference on four files, including a malformed
sequence at a read boundary that produced a 65,537-unit delivery. The
real-file tests checked the accumulated writes at `output.close()` and
read the file after closure.
A separate check of 173,816 raw partitions agreed with Node's one-shot
UTF-8 conversion and found complete scalars in every emitted string.
This comparison tests partition behavior within Node. The Lean decoder
characterization remains a premise.

Ship the executable Lean definitions, the proof and close model, the
emitter, and the Node wrapper. Use the hand-written program as a
reference for differential testing. [Reference program](line_prefix.mjs)

Provide a repeatable command that checks the proof, regenerates the
module from the checked declarations, and tests the result. Test a
supported source edit that changes the generated behavior and an
unsupported operation that fails translation.
Keep explicit expected-output cases for EOF truncation, malformed input
before LF, CRLF, supplementary characters, and consecutive or trailing
LFs. Use an LF-heavy chunk to exercise the expansion bound. Audit the
target theorem for proof holes and unexpected axioms.
