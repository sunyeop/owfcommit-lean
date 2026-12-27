import OwfCommit.Arguments.Implementation.Layout
import OwfCommit.Opening.TerminalCircuit.Arm
import OwfCommit.Opening.TerminalCircuit.Rail

/-! Emit the auxiliary control rail and its inverse read circuit. Extract the original address and the measured control bit from a basis description. -/
namespace OwfCommit.ArgumentImplementationRail

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open WordAlgorithmPredicate (Checks natEq natLt iteWord branch transfer)
open WordAlgorithmEqual (words)
open HonestImplementationBits (both neg)
open HonestImplementationCases (Bit)
open TerminalCircuitArm (Coord desc)
open scoped Classical
noncomputable section
open OpeningTerminalRail (mixer prepareWord readWord)
open TerminalCircuitRail (forget accept)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r q : X → ℕ} {u : X → Word}

theorem reverse {w : ∀ x, Steps (q x)} (input : Fits r u)
    (V : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => ((w x).reverse.map (fun g => (g.1,!g.2))).map rawStep) :=
  (InstructionReaderReverse.inverse input V).output fun x =>
    congrArg (serial encodeStep) (InstructionReaderReverse.inverse_map (w x)).symm

theorem hadamard (input : Fits r u) (Q : Computes r u (digits q)) :
    Commands r u (fun x => (mixer (q x)).map rawStep) :=
  GateStreamCodeCommands.one input (GateStreamCodeCommands.h (f := fun _ => false)
    input (literal input [false]) Q)

theorem rail {w : ∀ x, Steps (q x)} (input : Fits r u) (Q : Computes r u (digits q))
    (V : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => (prepareWord (w x)).map rawStep) ∧
    Commands r u (fun x => (readWord (w x)).map rawStep) := by
  have H := hadamard input Q
  have B := reverse (w := w) input V
  have F := GateStreamCodeControl.emit (ops := w) input Q V
  have R := GateStreamCodeControl.emit
    (ops := fun x => (w x).reverse.map fun g => (g.1,!g.2)) input Q B
  constructor
  · apply (concatenate input H F).output
    intro x
    simp only [prepareWord,List.map_append]
  · apply (concatenate input R H).output
    intro x
    simp only [readWord,List.map_append]
    rfl

theorem forget_eq {q : ℕ} (i : Coord (q+2)) :
    (desc i).take q = desc (forget i) := by
  apply List.ext_get
  · simp [desc]
    omega
  · intro j h g
    simp only [desc,forget,List.get_eq_getElem,List.getElem_take,List.getElem_ofFn,Equiv.symm_apply_apply]
    rfl

theorem coordinates {i : ∀ x, Coord (q x+2)} (input : Fits r u)
    (Q : Computes r u (digits q)) (V : Computes r u (fun x => desc (i x))) :
    Computes r u (fun x => desc (forget (i x))) ∧ Bit r u (fun x => accept (i x)) := by
  have J : Computes r u (digits fun x => (enableWire (q x)).val) := Q
  exact ⟨(take input V Q).output (fun _ => forget_eq _),
    neg input (readBit (v := fun x => (basis _).symm (i x)) (i := fun x => enableWire (q x))
      input V J)⟩

end
end OwfCommit.ArgumentImplementationRail
