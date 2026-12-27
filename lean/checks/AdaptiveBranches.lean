import OwfCommit.Circuits.AdaptiveControl.AdaptiveStreamAddress
import OwfCommit.Circuits.AdaptiveControl.AdaptiveFairDraw
import OwfCommit.Circuits.AdaptiveControl.AdaptiveMismatchReset
import OwfCommit.Circuits.AdaptiveControl.AdaptiveControlledWord
import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionSelectorDictionary
import OwfCommit.Circuits.AdaptiveControl.AdaptiveOpcodeExecution
import OwfCommit.Arguments.Reduction.DirectedIdentityCompiler
import OwfCommit.Circuits.Realization.NativeGateValidation
import OwfCommit.OneWayness.ReversibleOWF
import OwfCommit.Arguments.Reduction.DirectedStatementEdge

open OwfCommit OwfCommit.ClassicalInteraction OwfCommit.AdaptivePath
open OwfCommit.AdaptiveStreamAddress

namespace AdaptiveBranchesChecks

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

#guard (AdaptiveInstructionLayerDictionary.instructions 0).length == 0
#guard (AdaptiveInstructionLayerDictionary.instructions 1).length == 6
#guard (AdaptiveInstructionLayerDictionary.instructions 2).length == 16
#guard (AdaptiveInstructionLayerDictionary.instructions 3).length == 42

#guard AdaptiveInstructionSelectorDictionary.width 0 == 0
#guard AdaptiveInstructionSelectorDictionary.width 1 == 3
#check AdaptiveInstructionSelectorDictionary.initialized_invalid
#check AdaptiveInstructionSelectorDictionary.block_with_reference
#check AdaptiveControlledWord.block_with_reference
#guard (AdaptiveMismatchReset.word 0).length == 0
#guard (AdaptiveMismatchReset.word 3).length == 6
#check AdaptiveMismatchReset.failure_branch
#check AdaptiveFairDraw.bits_weight
#check AdaptiveVerifierTree.matchedTree_branch

private def instruction := FiniteGateSet.stepOf (.x (0 : Fin 1)) true
private def opBytes := GateStream.encodeStep (GateStream.rawStep instruction) ++ [true,false,true]

#guard ReversibleTransducerLogic.eval
  (AdaptiveOpcode.tests 1 opBytes.length (AdaptiveOpcode.index instruction)) opBytes.get
#guard !(ReversibleTransducerLogic.eval
  (AdaptiveOpcode.tests 1 opBytes.length (AdaptiveOpcode.index (FiniteGateSet.stepOf (.x (0 : Fin 1)))))
  opBytes.get)
#guard (DirectedIdentityCompiler.machine.run 3 (UniformDirectedCompiler.field [true,false] ++ [true,true])).map
  UniformWordMachine.Result.output == some [true,false]
#guard (DirectedIdentityCompiler.machine.run 0 (UniformDirectedCompiler.field [true,false])).isNone
#check AdaptiveOpcodeExecution.executes

private def emptyBlock : GateStream.Block := ⟨1,[],[],[]⟩

#guard (GateStream.decode (GateStream.encode emptyBlock)).isSome
#guard (GateStream.decode (GateStream.encode emptyBlock ++ [false])).isNone
#guard (GateStream.decode ((GateStream.encode emptyBlock).dropLast)).isNone
#guard (GateStream.decode (GateStream.encodeRaw
  ⟨1,[⟨.x 1,false⟩],[],[]⟩)).isNone
#guard (GateStream.decode (GateStream.encodeRaw
  ⟨2,[⟨.x 0,false⟩],[],[⟨.cnot 0 0,false⟩]⟩)).isNone
#check NativeGateValidation.native_all_dimensions
#check GatePayloadHeaderExecution.accepted_forward
#check DirectedStatementEdge.statement_entry
#check ReversibleOWF.of_owf

end AdaptiveBranchesChecks
