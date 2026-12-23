import V19AdaptiveStreamAddress
import V19AdaptiveFairDraw
import V19AdaptiveMismatchReset
import V19AdaptiveControlledWord
import V19AdaptiveInstructionSelectorDictionary
import V19AdaptiveOpcodeExecution
import V19DirectedIdentityCompiler
import V19NativeGateValidation
import V19ReversibleOWF
import V19DirectedStatementEdge

open OwfCommit OwfCommit.ClassicalInteraction OwfCommit.V19AdaptivePath
open OwfCommit.V19AdaptiveStreamAddress

namespace AdaptivePathChecks

/-- All paths have the same public output. The first branch stops immediately;
the second goes through a singleton and then a binary choice. -/
private def sampleTree : Tree Bool 1 :=
  .step (fun _ : Fin 2 => 1) fun i =>
    if i = 0 then .leaf true
    else .step (fun _ : Fin 1 => 1) fun _ =>
      .step (fun _ : Fin 2 => 1) fun _ => .leaf true

private def short : sampleTree.Path := ⟨0,()⟩
private def long (i : Fin 2) : sampleTree.Path := ⟨1,0,i,()⟩

example : padded sampleTree 4 short = [false,false,false,false] := by decide
example : padded sampleTree 4 (long 0) = [true,false,false,false] := by decide
example : padded sampleTree 4 (long 1) = [true,true,false,false] := by decide
example : segment (0 : Fin 1) = [] := by decide
example : sampleTree.outcome short = sampleTree.outcome (long 0) := rfl

#guard (V19AdaptiveInstructionLayerDictionary.instructions 0).length == 0
#guard (V19AdaptiveInstructionLayerDictionary.instructions 1).length == 6
#guard (V19AdaptiveInstructionLayerDictionary.instructions 2).length == 16
#guard (V19AdaptiveInstructionLayerDictionary.instructions 3).length == 42

#guard V19AdaptiveInstructionSelectorDictionary.width 0 == 0
#guard V19AdaptiveInstructionSelectorDictionary.width 1 == 3
#check V19AdaptiveInstructionSelectorDictionary.initialized_invalid
#check V19AdaptiveInstructionSelectorDictionary.block_with_reference
#check V19AdaptiveControlledWord.block_with_reference
#guard (V19AdaptiveMismatchReset.word 0).length == 0
#guard (V19AdaptiveMismatchReset.word 3).length == 6
#check V19AdaptiveMismatchReset.failure_branch
#check V19AdaptiveFairDraw.bits_weight
#check V19AdaptiveVerifierTree.matchedTree_branch

private def instruction := V19FiniteGateSet.stepOf (.x (0 : Fin 1)) true
private def opBytes := V19GateStream.encodeStep (V19GateStream.rawStep instruction) ++ [true,false,true]

#guard V19ReversibleTransducerLogic.eval
  (V19AdaptiveOpcode.tests 1 opBytes.length (V19AdaptiveOpcode.index instruction)) opBytes.get
#guard !(V19ReversibleTransducerLogic.eval
  (V19AdaptiveOpcode.tests 1 opBytes.length (V19AdaptiveOpcode.index (V19FiniteGateSet.stepOf (.x (0 : Fin 1)))))
  opBytes.get)
#guard (V19DirectedIdentityCompiler.machine.run 3 (V19UniformDirectedCompiler.field [true,false] ++ [true,true])).map
  V19UniformWordMachine.Result.output == some [true,false]
#guard (V19DirectedIdentityCompiler.machine.run 0 (V19UniformDirectedCompiler.field [true,false])).isNone
#check V19AdaptiveOpcodeExecution.executes

private def emptyBlock : V19GateStream.Block := ⟨1,[],[],[]⟩

#guard (V19GateStream.decode (V19GateStream.encode emptyBlock)).isSome
#guard (V19GateStream.decode (V19GateStream.encode emptyBlock ++ [false])).isNone
#guard (V19GateStream.decode ((V19GateStream.encode emptyBlock).dropLast)).isNone
#guard (V19GateStream.decode (V19GateStream.encodeRaw
  ⟨1,[⟨.x 1,false⟩],[],[]⟩)).isNone
#guard (V19GateStream.decode (V19GateStream.encodeRaw
  ⟨2,[⟨.x 0,false⟩],[],[⟨.cnot 0 0,false⟩]⟩)).isNone
#check V19NativeGateValidation.native_all_dimensions
#check V19GatePayloadHeaderExecution.accepted_forward
#check V19DirectedStatementEdge.statement_entry
#check V19ReversibleOWF.of_owf

end AdaptivePathChecks
