import ActionModel
import PrefixProgram

namespace LinePrefixJS.PrefixExamples

open ActionModel

private def emptyRun := run PrefixProgram.main [] [.runMain, .closeInput, .completeOutput]
private def wholeRun :=
  run PrefixProgram.main ["hello\nworld\n"]
    [.runMain, .deliverChunk, .closeInput, .completeOutput, .completeOutput]
private def splitRun :=
  run PrefixProgram.main ["hel", "", "lo\n", "world\n"]
    [.runMain, .deliverChunk, .completeOutput, .deliverChunk, .deliverChunk, .completeOutput,
      .deliverChunk, .closeInput, .completeOutput, .completeOutput, .completeOutput]

#guard emptyRun.toOption.map (fun s => (s.output, s.hasOutstandingWork, s.trace)) ==
  some ("", false, [.mainCompleted, .inputClosed, .outputCloseRequested, .outputClosed])
#guard wholeRun.toOption.map (fun s => (s.output, s.hasOutstandingWork)) ==
  some ("> hello\n> world\n", false)
#guard splitRun.toOption.map (fun s => (s.output, s.hasOutstandingWork)) ==
  wholeRun.toOption.map (fun s => (s.output, s.hasOutstandingWork))
#guard splitRun.toOption.map (fun s => s.trace.contains (.writeSubmitted "")) == some true

#guard (run PrefixProgram.main ["a"] []).toOption.map (fun s => (s.mainReady, s.hasOutstandingWork)) ==
  some (true, true)
#guard (run PrefixProgram.main ["a"] [.runMain]).toOption.map
  (fun s => (s.mainReady, s.outputQueue.isEmpty, s.hasOutstandingWork)) ==
  some (false, true, true)

private def requestClose := [Step.runMain, .deliverChunk, .closeInput]

#guard (run PrefixProgram.main ["a"] requestClose).toOption.map
  (fun s => (s.output, s.outputQueue, s.hasOutstandingWork, s.programState)) ==
  some ("", [.write "> a", .close], true, some false)

#guard (run PrefixProgram.main ["a"] (requestClose ++ [.completeOutput])).toOption.map
  (fun s => (s.output, s.outputQueue, s.hasOutstandingWork)) ==
  some ("> a", [.close], true)
#guard (run PrefixProgram.main ["a"] (requestClose ++ [.completeOutput, .completeOutput])).toOption.map
  (fun s => (s.output, s.outputPhase, s.hasOutstandingWork)) ==
  some ("> a", .closed, false)
#guard (run PrefixProgram.main ["a"] requestClose).toOption.map
  (fun s => (execute (write "late") s).toOption.isNone) == some true

private def countEvents : Action Nat Unit := do
  openUtf8Input "in.txt"
  onEvent 0 fun count _ => pure (count + 1)

#guard (run countEvents ["a"] [.runMain, .deliverChunk, .closeInput]).toOption.bind
  Runtime.programState == some 2

end LinePrefixJS.PrefixExamples
