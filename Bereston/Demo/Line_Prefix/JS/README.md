# Lean line prefix demo

The demo prefixes each line with `> ` and copies every decoded scalar,
including LF. It reads UTF-8 from `in.txt` and writes UTF-8 to `out.txt`
in the working directory. The transformation is defined in
`../Spec.lean`.
`line_prefix.mjs` is a handwritten example.

## Build and run

From the repository root, build the Lean proof and emitter and generate
JavaScript from the program entry point.

```sh
./build Bereston.Demo.Line_Prefix.JS
lake env lean Bereston/Demo/Line_Prefix/JS/Generate.lean
node Bereston/Demo/Line_Prefix/JS/run.mjs
```

To use a different working directory for `in.txt` and `out.txt`, run
`node` there with the path to `Bereston/Demo/Line_Prefix/JS/run.mjs`.

`Generate.lean` translates `main` from `derived/Program.lean` into
`generated.mjs`. The generated program opens both streams, registers the
transition and its initial state, and issues the writes and close request.
`run.mjs` launches it with the runtime in `runtime.mjs`, which adapts the
actions and explicit handler state to Node's stream APIs.

## Verify

From the repository root, run the Lean comparator on the current submission.

```sh
./check line-prefix-js
```

The comparator stages the JS challenge, program, and proofs together with
their line-prefix and UTF-8 specification imports. Pass `--paranoid` to run
the bundled external kernels as well.
The configurations are `comparator/line-prefix-js.json` and
`comparator/line-prefix-spec.json`.

Review `NodeModel.lean`, `Challenge.lean`, the shared Lean sources,
and the checker configuration and scripts when judging a submission.
The submitted files are `derived/Program.lean` and `derived/Solution.lean`.
The standalone `./check line-prefix-spec` verifies the decidability instances
and the whole-text existence and uniqueness theorem. The JS checker
verifies the program entry point and the three streaming guarantees below.

- `correct_at_close` establishes that the ordered submissions through
  the close request encode the required output. It covers every finite
  byte input, including malformed UTF-8, under `node_v26_utf8_streaming_decoder`
  and the ordered delivery contract.
- `correct_at_exit` establishes that a run with no outstanding work
  has closed the output and completed the required writes in order.
- `can_finish` establishes that every valid finite execution prefix
  can be extended to a run with no outstanding work.

Run the local build, emitter checks, and Node integration tests with
`./Bereston/Demo/Line_Prefix/JS/check.sh` from the repository root.
The suite checks the generated program with all raw
partitions of short UTF-8 fixtures and with real files. It checks
explicit expected bytes both at the actual close request and after
process exit. It also verifies that a supported source edit changes the
generated behavior and unsupported forms are rejected.

See `ACTION_FRAMING.md` for the runtime model's scope and `DESIGN.md`
for the translation rules and Node contracts.
