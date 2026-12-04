namespace LinePrefixJS.ActionModel

/-- Whether the next input character is at the start of a line. -/
abbrev State := Bool

inductive ProgramEvent where
  | data (chunk : String)
  | inputClosed

/-- Instructions for a program with one simulated input and one simulated output. -/
inductive Action : Type → Type 1 where
  | pure (value : α) : Action α
  | openInput (path : String) (next : Action α) : Action α
  | openOutput (path : String) (next : Action α) : Action α
  | onEvent (initial_state : State) (handler : State → ProgramEvent → Action State)
      (next : Action α) : Action α
  | write (text : String) (next : Action α) : Action α
  | closeOutput (next : Action α) : Action α

def Action.bind (action : Action α) (continueWith : α → Action β) : Action β :=
  match action with
  | .pure value => continueWith value
  | .openInput path next => .openInput path (next.bind continueWith)
  | .openOutput path next => .openOutput path (next.bind continueWith)
  | .onEvent initial_state handler next => .onEvent initial_state handler (next.bind continueWith)
  | .write text next => .write text (next.bind continueWith)
  | .closeOutput next => .closeOutput (next.bind continueWith)

instance : Monad Action where
  pure := Action.pure
  bind := Action.bind

def openUtf8Input (path : String) : Action Unit := .openInput path (pure ())
def openUtf8Output (path : String) : Action Unit := .openOutput path (pure ())
def onEvent (initial_state : State) (handler : State → ProgramEvent → Action State) : Action Unit :=
  .onEvent initial_state handler (pure ())
def write (text : String) : Action Unit := .write text (pure ())
def closeOutput : Action Unit := .closeOutput (pure ())

def prefixChunk (atLineStart : Bool) (chunk : String) : Bool × String :=
  chunk.foldl (init := (atLineStart, "")) fun (startsLine, output) c =>
    let output := if startsLine then output ++ "> " else output
    (c == '\n', output.push c)

def transition (atLineStart : State) : ProgramEvent → Action State
  | .data chunk => do
    let (at_line_start', text) := prefixChunk atLineStart chunk
    write text
    pure at_line_start'
  | .inputClosed => do
    closeOutput
    pure atLineStart

def main : Action Unit := do
  openUtf8Input "in.txt"
  openUtf8Output "out.txt"
  onEvent true transition

inductive OutputOperation where
  | write (text : String)
  | close
  deriving BEq, Repr

inductive Event where
  | mainCompleted
  | dataDelivered (chunk : String)
  | inputClosed
  | writeSubmitted (text : String)
  | writeCompleted (text : String)
  | outputCloseRequested
  | outputClosed
  deriving BEq, Repr

inductive InputPhase where
  | unopened
  | reading
  | closed
  deriving BEq

inductive OutputPhase where
  | unopened
  | accepting
  | closing
  | closed
  deriving BEq

structure Runtime where
  mainReady : Bool := true
  remainingInput : List String
  inputPhase : InputPhase := .unopened
  programState : State := false
  eventHandler : Option (State → ProgramEvent → Action State) := none
  outputPhase : OutputPhase := .unopened
  outputQueue : List OutputOperation := []
  completedWrites : List String := []
  trace : List Event := []

def Runtime.hasOutstandingWork (runtime : Runtime) : Bool :=
  runtime.mainReady || runtime.inputPhase == .reading || !runtime.outputQueue.isEmpty

def Runtime.output (runtime : Runtime) : String :=
  String.join runtime.completedWrites

private def Runtime.record (runtime : Runtime) (event : Event) : Runtime :=
  { runtime with trace := runtime.trace ++ [event] }

/-- Run one action to completion without interleaving another delivery. -/
def execute (action : Action α) (runtime : Runtime) : Except String (α × Runtime) := do
  match action with
  | .pure value => return (value, runtime)
  | .openInput path next =>
    unless path == "in.txt" && runtime.inputPhase == .unopened do
      throw "expected to open in.txt once"
    execute next { runtime with inputPhase := .reading }
  | .openOutput path next =>
    unless path == "out.txt" && runtime.outputPhase == .unopened do
      throw "expected to open out.txt once"
    execute next { runtime with outputPhase := .accepting }
  | .onEvent initial_state handler next =>
    unless runtime.eventHandler.isNone do
      throw "expected one program event handler"
    execute next { runtime with programState := initial_state, eventHandler := some handler }
  | .write text next =>
    unless runtime.outputPhase == .accepting do
      throw "output stream is not accepting writes"
    let queued := { runtime with outputQueue := runtime.outputQueue ++ [OutputOperation.write text] }
    execute next (queued.record (.writeSubmitted text))
  | .closeOutput next =>
    unless runtime.outputPhase == .accepting do
      throw "output stream cannot be closed"
    let queued := { runtime with
      outputPhase := .closing
      outputQueue := runtime.outputQueue ++ [OutputOperation.close] }
    execute next (queued.record .outputCloseRequested)

private def Runtime.dispatch (runtime : Runtime) (event : ProgramEvent) :
    Except String Runtime := do
  let some handler := runtime.eventHandler
    | throw "no program event handler is registered"
  let (program_state, runtime_state) ← execute (handler runtime.programState event) runtime
  return { runtime_state with programState := program_state }

/-- The environment chooses when to deliver the next chunk or complete the head of the queue. -/
inductive Step where
  | runMain
  | deliverChunk
  | closeInput
  | completeOutput
  deriving Repr

def step (runtime : Runtime) (event : Step) : Except String Runtime := do
  match event with
  | .runMain =>
    unless runtime.mainReady do
      throw "main has already run"
    let (_, runtime_state) ← execute main { runtime with mainReady := false }
    return runtime_state.record .mainCompleted
  | .deliverChunk =>
    unless runtime.inputPhase == .reading do
      throw "input stream is not reading"
    let chunk :: remaining := runtime.remainingInput
      | throw "no input chunk remains"
    let delivering := { runtime with remainingInput := remaining }
    (delivering.record (.dataDelivered chunk)).dispatch (.data chunk)
  | .closeInput =>
    unless runtime.inputPhase == .reading && runtime.remainingInput.isEmpty do
      throw "input closes after the last chunk"
    let closing := { runtime with inputPhase := .closed }
    (closing.record .inputClosed).dispatch .inputClosed
  | .completeOutput =>
    match runtime.outputQueue with
    | [] => throw "no output operation is pending"
    | .write text :: remaining =>
      let runtime_state := { runtime with
        outputQueue := remaining
        completedWrites := runtime.completedWrites ++ [text] }
      return runtime_state.record (.writeCompleted text)
    | .close :: remaining =>
      let runtime_state := { runtime with outputQueue := remaining, outputPhase := .closed }
      return runtime_state.record .outputClosed

/-- A script may stop at any snapshot. Check `hasOutstandingWork` to tell whether it finished. -/
def run (input : List String) (script : List Step) : Except String Runtime :=
  script.foldlM step { remainingInput := input }

section Examples

private def emptyRun := run [] [.runMain, .closeInput, .completeOutput]
private def wholeRun :=
  run ["hello\nworld\n"] [.runMain, .deliverChunk, .closeInput, .completeOutput, .completeOutput]
private def splitRun :=
  run ["hel", "", "lo\n", "world\n"]
    [.runMain, .deliverChunk, .completeOutput, .deliverChunk, .deliverChunk, .completeOutput,
      .deliverChunk, .closeInput, .completeOutput, .completeOutput, .completeOutput]

#guard emptyRun.toOption.map (fun s => (s.output, s.hasOutstandingWork, s.trace)) ==
  some ("", false, [.mainCompleted, .inputClosed, .outputCloseRequested, .outputClosed])
#guard wholeRun.toOption.map (fun s => (s.output, s.hasOutstandingWork)) ==
  some ("> hello\n> world\n", false)
#guard splitRun.toOption.map (fun s => (s.output, s.hasOutstandingWork)) ==
  wholeRun.toOption.map (fun s => (s.output, s.hasOutstandingWork))
#guard splitRun.toOption.map (fun s => s.trace.contains (.writeSubmitted "")) == some true

#guard (run ["a"] []).toOption.map (fun s => (s.mainReady, s.hasOutstandingWork)) ==
  some (true, true)
#guard (run ["a"] [.runMain]).toOption.map
  (fun s => (s.mainReady, s.outputQueue.isEmpty, s.hasOutstandingWork)) ==
  some (false, true, true)

private def requestClose := [Step.runMain, .deliverChunk, .closeInput]

#guard (run ["a"] requestClose).toOption.map
  (fun s => (s.output, s.outputQueue, s.hasOutstandingWork, s.programState)) ==
  some ("", [.write "> a", .close], true, false)

private def closeUpdatesState : Except String Runtime := do
  let setup : Action Unit := do
    openUtf8Input "in.txt"
    onEvent true fun atLineStart _ => pure (!atLineStart)
  let (_, runtime_state) ← execute setup { mainReady := false, remainingInput := ["a"] }
  [.deliverChunk, .closeInput].foldlM step runtime_state

#guard closeUpdatesState.toOption.map Runtime.programState == some true
#guard (run ["a"] (requestClose ++ [.completeOutput])).toOption.map
  (fun s => (s.output, s.outputQueue, s.hasOutstandingWork)) ==
  some ("> a", [.close], true)
#guard (run ["a"] (requestClose ++ [.completeOutput, .completeOutput])).toOption.map
  (fun s => (s.output, s.outputPhase, s.hasOutstandingWork)) ==
  some ("> a", .closed, false)
#guard (run ["a"] requestClose).toOption.map (fun s => (execute (write "late") s).toOption.isNone)
  == some true

end Examples

end LinePrefixJS.ActionModel
