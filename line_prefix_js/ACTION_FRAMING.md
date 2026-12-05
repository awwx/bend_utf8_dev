# Model and translate the whole line-prefix program

Integrate the pure Lean action model into the line-prefix proof and
translation pipeline. The program proved in Lean and the program
translated to JavaScript should share one entry point. The Lean entry
point opens the two streams, registers the event handler, writes the
transformed text, and requests output close. The generated program reads
`in.txt` and writes `out.txt` through Node's UTF-8 streams.
`PrefixLaws.lean` specifies the text transformation. The hand-written
`line_prefix.mjs` serves as an example implementation.

## Module layout and review boundary

- Rename `ActionModel.lean` to `NodeModel.lean` and use it in place of
  `PrefixModel.lean`. Keep it independent of line prefixing. It defines
  the actions, event dispatch, and pure runtime for one input and one
  output stream. Keep the decoder replay and UTF-8 encoding definitions
  needed to state the byte-level guarantees on the reviewed side.
- Move the prefix program to `derived/Program.lean` in place of
  `derived/Handler.lean`. Its `main : Action State Unit` uses `Bool` as
  its program state. Its transition consumes the current state and an
  event and returns an `Action State State`. The runtime saves that
  returned state before delivering another event.
- Keep `PrefixLaws.lean` as the independent whole-text specification.
  `PrefixChallenge.lean` declares the program entry point and theorem
  statements. The comparator checks `derived/Proof.lean` against those
  statements using the submitted program. Keep the decidability
  instances on the submission side. `Generate.lean` translates the
  same `main` the comparator checks.
- Remove `PrefixExamples.lean` and the `ActionPrototype` Lake target.
  The whole-text laws and the theorems about running `main` cover the
  example outcomes. Update the primary build, check, and generation
  paths and retire the old handler and replay model.

## Pure execution model

Lean performs no file I/O. A run receives a list of decoded `String`
chunks representing the contents of the simulated input file and a
script that chooses when to run `main`, deliver the next chunk, close
input, or complete the head of the output queue. Start with `main`
pending. Run setup and each handler action to completion before
another delivery. Input closes after the final chunk, including any
text from decoder finalization.

The model distinguishes submitting a write from completing it.
Output operations complete in submission order. A close request queues
closure behind previously submitted writes and immediately ends write
acceptance. A write after that request is invalid. The trace records
submissions, close requests, and completions separately. Outstanding
work includes a pending `main`, input waiting for delivery or closure,
and any queued output operation. A script can end at an intermediate
snapshot with outstanding work.

A data handler may submit zero, one, or multiple writes, including
empty writes. The prefix program carries the line-start flag across
deliveries. Its input-close handler requests output close.
The model covers successful finite-file runs. Stream errors,
cancellation, backpressure, and resource reference controls are outside
this scope.

## Correctness and completion

Keep the existence and uniqueness theorem for `prefix_lines`. State the
streaming guarantees about executions of the submitted `main` in
`NodeModel`. Quantify over the environment's choices of when to complete
output, including delaying every write until after close is requested.

- **At the close request.** All input has been delivered, and the
  concatenated writes submitted so far satisfy `prefix_lines` for the
  whole decoded input. For any finite input bytes and raw buffer
  partition, `node_characterization` connects that input to ordered
  `decode_buffer` emissions and `decode_done`. Allow deliveries to
  split or coalesce those emissions at scalar boundaries, and allow
  empty deliveries. Keep the proof that encoding the writes in order
  gives the valid UTF-8 encoding of their concatenation. This covers
  malformed input, including a truncated final sequence.
- **At exit.** A reachable snapshot with no outstanding work has
  closed its output stream and completed all its submitted writes, in
  order. Its completed output satisfies the same whole-file guarantee.
- **Progress.** For every finite input, setup, successive input
  deliveries, input close, and queued output completions can all
  succeed. Every valid finite execution can be extended to a finished
  run with no outstanding work. This includes the empty script.
  External delivery and completion remain assumptions when applying
  the model to Node.

## Translation and runtime

Translate the elaborated `main`, including the handler it registers and
its executable dependencies. Keep the generated JavaScript as close as
feasible to the Lean program's structure, action order, and explicit
state flow. Extend the emitter only for the action
forms, event cases, and Lean constructs that the program needs. Keep
the existing string and scalar mappings. The program may use ordinary
Lean `do` notation for the supported actions. Reject unsupported forms
with a diagnostic pointing to the offending definition or expression.
Keep reflection and code generation independent of prefixing, so a
supported change to a path, prefix, or action sequence appears in the
generated program through the same translation rules.

Use a small handwritten JavaScript runtime for opening UTF-8 streams,
registering input callbacks, submitting writes, and requesting close.
Generated code chooses the paths, invokes these operations, and
supplies the event transition and its initial state. The runtime
bridges the functional actions to Node's imperative APIs. It keeps the
current state between callbacks, passes it to the generated handler
with the event, and saves the returned state. `run.mjs` launches the
generated entry point and provides or imports this runtime. Node drives
actual delivery, write completion, closure, and process exit.

The Lean proof checks the program under the reviewed model's rules.
Applying it to the runnable program trusts the translation, JavaScript
representations, adapter, and Node's decoding and successful stream
operation contracts. Maintain the documented assumptions about Node
string sizes and available resources.

## Verification

Update `build` and `check` for the new module layout and comparator
obligations. Preserve support for `check --paranoid`. Update `check.sh`
to generate and run JavaScript from `main`, check output bytes against
the expected results from the laws, and retain the checks that a
supported source edit changes the generated behavior and an
unsupported definition is rejected. Exercise process exit through the
generated executable.
