# A pure Lean model of the line-prefix program

Use Lean values to represent the program, its inputs, and its execution.
`ActionModel.lean` defines the runtime, `PrefixProgram.lean` defines the
line-prefix algorithm and program, and `PrefixExamples.lean` exercises
both. From `line_prefix_js`, run `lake build ActionPrototype` to check
the model and examples. Formal proofs can follow once we agree on the shape.

The model performs no real I/O. Each run receives the contents of the
simulated `in.txt` as Lean values. Opening the files, delivering input,
writing output, and closing the streams are all modeled operations on
Lean state. The runner returns the simulated output as part of its
result.

## Program and actions

For each program state type `State`, the monad `Action State α` sequences
modeled operations and returns a value of type `α`. The prefix program
uses `Bool` for `State`. Write `main : Action State Unit` in ordinary Lean `do`
notation. It opens the UTF-8 input `in.txt` and output `out.txt`, then
registers the initial program state and a transition function of type
`State → ProgramEvent → Action State State`. The runtime starts delivering
events after setup completes. For each event it runs the action and saves
the returned program state before delivering another event.

The program state is a line-start flag. On a data event, the program
submits one write per delivered chunk, including an empty resulting
string. For each character it emits `> ` before that character if it is
the first character of the input or follows LF. A chunk boundary has no
effect on this rule. A trailing LF adds no prefix on its own. On the
input-close event, the program requests output close and returns the flag
it received. The runtime delivers this event after the last data event,
including any decoder finalization text. The model uses the same
successful path as `line_prefix_js/run.mjs:5`.

## Execution and outstanding work

Start with `main` ready to run as the initial outstanding work. Running
`main` completes that piece of work and leaves stream operations for the
runtime to drive. Keep enough state to tell what can run now and what is
waiting for delivery or completion. A state with nothing ready can still
have outstanding work. The stream operations that can deliver events
account for outstanding work.

Model the output stream as a queue of operations in submission order.
In the model each operation waits for the preceding operation to
complete. Submitting a write queues it for later completion. Requesting
output close queues a final operation behind the writes already
submitted and immediately stops the stream from accepting further
writes. A write after a close request is invalid in a successful run,
even while earlier writes are still pending.

Allow the last data callback, input close, and output close completion
to be separate steps. A run is finished when it has no outstanding
work. Returning from `main` and requesting output close can each leave
work for later steps.

Use a pure runner that takes an explicit environment script and
returns an observable trace and final state. Give the step rules enough
flexibility to exercise different timings for input delivery and output
completion. Supply the simulated file contents as decoded Lean strings.
The script determines when those chunks are delivered, in order.
A later model can use `node_characterization` to relate delivered text
to input bytes, including malformed UTF-8 and text from decoder
finalization.

## Future properties

The model should distinguish the point at which the submitted output is
correct from the point at which the program can exit. At the request to
close the output, concatenating the submitted writes should give the
line-prefix transformation of the whole delivered input. At normal
model exit, the output close should have completed.

For any finite input, assume the environment eventually delivers the
whole decoded file and its input-close event, each pending stream
operation eventually completes when its prerequisites are met, and
ready actions eventually run. Under these assumptions, execution should
eventually reach a state with no outstanding work. State the modeled
exit condition separately from the progress assumptions so a schedule
that stops while a write is pending cannot count as a completed run.

## Example runs

- Empty input reaches output close completion and leaves no work.
- A line split across chunks, with an empty delivery in between, has the
  same output as a single delivery. Include an LF at a chunk boundary.
- Delay input delivery after setup. The runtime still has outstanding
  work while it waits.
- Delay the last write until after output close is requested, then
  delay close completion separately. Both intermediate states still
  have outstanding work, and the final state has none.

## Prototype scope

- Cover successful finite-file runs. Keep Node errors, cancellation,
  backpressure, servers, and resource reference controls outside the
  prototype.
- Keep ready actions and pending operations visible in the state so a
  later theorem can quantify over all schedules satisfying the progress
  assumptions. Scripted examples are sufficient for the prototype.
