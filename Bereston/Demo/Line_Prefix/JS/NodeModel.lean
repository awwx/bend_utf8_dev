import Bereston.UTF8.Spec

namespace Bereston.Demo.Line_Prefix.JS.NodeModel

open Bereston.UTF8.Spec

inductive ProgramEvent where
  | data (chunk : String)
  | inputClosed

/-- Instructions for a program with one simulated input and one simulated output. -/
inductive Action (State : Type) : Type → Type 1 where
  | pure (value : α) : Action State α
  | openInput (path : String) (next : Action State α) : Action State α
  | openOutput (path : String) (next : Action State α) : Action State α
  | onEvent (initial_state : State) (handler : State → ProgramEvent → Action State State)
      (next : Action State α) : Action State α
  | write (text : String) (next : Action State α) : Action State α
  | closeOutput (next : Action State α) : Action State α

def Action.bind (action : Action State α) (continueWith : α → Action State β) : Action State β :=
  match action with
  | .pure value => continueWith value
  | .openInput path next => .openInput path (next.bind continueWith)
  | .openOutput path next => .openOutput path (next.bind continueWith)
  | .onEvent initial_state handler next => .onEvent initial_state handler (next.bind continueWith)
  | .write text next => .write text (next.bind continueWith)
  | .closeOutput next => .closeOutput (next.bind continueWith)

instance : Monad (Action State) where
  pure := Action.pure
  bind := Action.bind

def openUtf8Input (path : String) : Action State Unit := .openInput path (pure ())
def openUtf8Output (path : String) : Action State Unit := .openOutput path (pure ())
def onEvent (initial_state : State) (handler : State → ProgramEvent → Action State State) :
    Action State Unit :=
  .onEvent initial_state handler (pure ())
def write (text : String) : Action State Unit := .write text (pure ())
def closeOutput : Action State Unit := .closeOutput (pure ())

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

structure Runtime (State : Type) where
  pendingMain : Option (Action State Unit) := none
  remainingInput : List String
  inputPhase : InputPhase := .unopened
  eventHandler : Option (State × (State → ProgramEvent → Action State State)) := none
  outputPhase : OutputPhase := .unopened
  outputQueue : List OutputOperation := []
  completedWrites : List String := []
  trace : List Event := []

def Runtime.mainReady (runtime : Runtime State) : Bool :=
  runtime.pendingMain.isSome

def Runtime.programState (runtime : Runtime State) : Option State :=
  runtime.eventHandler.map Prod.fst

def Runtime.hasOutstandingWork (runtime : Runtime State) : Bool :=
  runtime.mainReady || runtime.inputPhase == .reading || !runtime.outputQueue.isEmpty

def Runtime.output (runtime : Runtime State) : String :=
  String.join runtime.completedWrites

private def Runtime.record (runtime : Runtime State) (event : Event) : Runtime State :=
  { runtime with trace := runtime.trace ++ [event] }

/-- Run one action to completion without interleaving another delivery. -/
def execute (action : Action State α) (runtime : Runtime State) :
    Except String (α × Runtime State) := do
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
    execute next { runtime with eventHandler := some (initial_state, handler) }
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

private def Runtime.dispatch (runtime : Runtime State) (event : ProgramEvent) :
    Except String (Runtime State) := do
  let some (state, handler) := runtime.eventHandler
    | throw "no program event handler is registered"
  let (program_state, runtime_state) ← execute (handler state event) runtime
  return { runtime_state with eventHandler := some (program_state, handler) }

/-- The environment chooses when to deliver the next chunk or complete the head of the queue. -/
inductive Step where
  | runMain
  | deliverChunk
  | closeInput
  | completeOutput
  deriving Repr

def step (runtime : Runtime State) (event : Step) : Except String (Runtime State) := do
  match event with
  | .runMain =>
    let some main := runtime.pendingMain
      | throw "no main action is pending"
    let (_, runtime_state) ← execute main { runtime with pendingMain := none }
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

/-- The initial snapshot has only the program entry point ready to run. -/
def start (main : Action State Unit) (input : List String) : Runtime State :=
  { pendingMain := some main, remainingInput := input }

def runFrom (runtime : Runtime State) : List Step → Except String (Runtime State)
  | [] => .ok runtime
  | event :: more =>
    match step runtime event with
    | .ok next => runFrom next more
    | .error message => .error message

/-- A script may stop at any snapshot. Check `hasOutstandingWork` to tell whether it finished. -/
def run (main : Action State Unit) (input : List String) (script : List Step) :
    Except String (Runtime State) :=
  runFrom (start main input) script

/-- Output submissions, including the request to close, in trace order. -/
def submissions (trace : List Event) : List OutputOperation :=
  trace.filterMap fun
    | .writeSubmitted text => some (.write text)
    | .outputCloseRequested => some .close
    | _ => none

/-- Replay the raw decoder calls, including its final emission. -/
def emissions (D : UTF8_Streaming_Decoder) (state : D.State) : List ByteArray → List String
  | [] => [D.decode_done state]
  | buffer :: more =>
    let (text, next) := D.decode_buffer state buffer
    text :: emissions D next more

/-- Encode a sequence of complete scalars per the UTF-8 writer contract. -/
def encodeText (text : String) : List UInt8 :=
  text.toList.flatMap fun c => (encoding c.val).getD []

end Bereston.Demo.Line_Prefix.JS.NodeModel
