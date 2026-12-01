# Lean line prefix demo

The demo prefixes each line with `> ` and copies every decoded scalar,
including LF. It reads UTF-8 from `in.txt` and writes UTF-8 to `out.txt`
in the working directory. The demo uses Lean 4.35.0 and was checked with
Node 26.13.1. [Transformation rules](FRAMING.md#required-text-transformation)

## Build and run

From the repository root, enter `line_prefix_js` and build the proof
and emitter before regenerating the handler.

```sh
cd line_prefix_js
lake build && lake env lean Generate.lean
```

With `in.txt` in the current directory, run the Node wrapper. From a
different working directory, pass Node the path to `run.mjs`.

```sh
node run.mjs
```

`Generate.lean` imports the checked proof and passes the two handler
declarations to `#emitJS`. The command reads their elaborated bodies and
writes `generated.mjs`, which the wrapper imports. The handwritten
`line_prefix.mjs` serves as the reference in the tests.
[Generation command](Generate.lean), [Wrapper](run.mjs), [Reference](line_prefix.mjs)

## Verify

From `line_prefix_js`, run the proof build, axiom audit, emitter checks,
and Node tests together.

```sh
./check.sh
```

The tests compile a scratch copy of the Lean handler with a changed
prefix and check that the output changes. They check rejection of an
unsupported list operation and a custom character equality instance.
The Node tests check every raw partition of the short fixtures, compare
real file output with the handwritten program and explicit expected
bytes, and capture the submitted writes at the actual `output.close()`
call. [Lean checks](Checks.lean), [Node tests](check.mjs)

## Specification and implementation

- `prefix_lines` specifies the output piece for each input position and the concatenation of those pieces. [Text specification](TextSpec.lean)
- `handle` folds over a decoded string and returns the next line state and the text to write. [Executable Lean handler](Handler.lean)
- `correct_at_close` proves that the ordered writes at the output close request satisfy `prefix_lines` for the input bytes' specified decoding, including malformed UTF-8. It also proves that the encoded writes form a valid UTF-8 encoding of that result. The theorem assumes `node_characterization`, an ordered raw partition, and delivery of the decoded scalars in order. [Proof and close model](Proof.lean)
- The emitter checks resolved primitives, types, and reachable ordinary definitions before generating JavaScript. The representation, primitive mappings, and successful Node I/O remain trusted. [Emitter](Emitter.lean), [Lean subset and Node contracts](DESIGN.md#lean-subset-and-emitter)
