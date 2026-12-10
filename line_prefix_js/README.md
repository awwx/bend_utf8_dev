# Lean line prefix demo

The demo prefixes each line with `> ` and copies every decoded scalar,
including LF. It reads UTF-8 from `in.txt` and writes UTF-8 to `out.txt`
in the working directory. `PrefixLaws.lean` specifies the transformation.
`line_prefix.mjs` is a handwritten example.

## Build and run

From the repository root, build the Lean proof and emitter and generate
JavaScript from the program entry point.

```sh
cd line_prefix_js
./build && lake env lean Generate.lean
node run.mjs
```

To use a different working directory for `in.txt` and `out.txt`, run
`node` there with the path to `line_prefix_js/run.mjs`.

`Generate.lean` translates `main` from `derived/Program.lean` into
`generated.mjs`. The generated program opens both streams, registers the
transition and its initial state, and issues the writes and close request.
`run.mjs` launches it with the runtime in `runtime.mjs`, which adapts the
actions and explicit handler state to Node's stream APIs.

## Verify

From `line_prefix_js`, run the Lean comparator on the current submission.

```sh
./check
```

Both `build` and `check` refresh the ignored `spec/` directory from
`../lean/spec`. Lake builds those copies as a library in the same
package. `check` runs `lake comparator` directly in the project
directory. Pass `--paranoid` to run the bundled external kernels as well.

The reviewed Lean inputs are `PrefixLaws.lean`, `NodeModel.lean`,
`PrefixChallenge.lean`, and `../lean/spec/UTF8_Spec.lean`. Use reviewed
copies of the checker configuration and scripts when judging a
submission. The submitted files are `derived/Program.lean`,
`derived/PositionDecidable.lean`, and `derived/Proof.lean`. The checker
compares the program entry point, the two decision procedures, and the
proofs against the challenge.

- `prefixLines_exists_unique_proved` establishes that the whole-text
  specification determines exactly one output for every input string.
- `correct_at_close` establishes that the ordered submissions through
  the close request encode the required output. It covers every finite
  byte input, including malformed UTF-8, under `node_v26_utf8_streaming_decoder`
  and the ordered delivery contract.
- `correct_at_exit` establishes that a run with no outstanding work
  has closed the output and completed the required writes in order.
- `can_finish` establishes that every valid finite execution prefix
  can be extended to a run with no outstanding work.

Run the local build, emitter checks, and Node integration tests with
`./check.sh`. The suite checks the generated program with all raw
partitions of short UTF-8 fixtures and with real files. It checks
explicit expected bytes both at the actual close request and after
process exit. It also verifies that a supported source edit changes the
generated behavior and unsupported forms are rejected.

See `ACTION_FRAMING.md` for the runtime model's scope and `DESIGN.md`
for the translation rules and Node contracts.
