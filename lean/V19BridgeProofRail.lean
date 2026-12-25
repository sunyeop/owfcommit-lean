import V19BridgeProofLayout
import V19LastProofArm
import V19LastProofRail

/-! Emit the auxiliary control rail and its inverse read circuit. Extract the original address and the measured control bit from a basis description. -/
namespace OwfCommit.V19BridgeProofRail

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19CircuitProofTable (room lift)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19RoutineProofPredicate (Checks natEq natLt iteWord branch transfer)
open V19RoutineProofEqual (words)
open V19HonestProofBits (both neg)
open V19HonestProofCases (Bit)
open V19LastProofArm (Coord desc)
open scoped Classical
noncomputable section
open V19OpeningTerminalRail (mixer prepareWord readWord)
open V19LastProofRail (forget accept)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r q : X → ℕ} {u : X → Word}

theorem reverse {w : ∀ x, Steps (q x)} (input : Fits r u)
    (V : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => ((w x).reverse.map (fun g => (g.1,!g.2))).map rawStep) :=
  (V19ReadProofReverse.inverse input V).output fun x =>
    congrArg (serial encodeStep) (V19ReadProofReverse.inverse_map (w x)).symm

theorem hadamard (input : Fits r u) (Q : Computes r u (digits q)) :
    Commands r u (fun x => (mixer (q x)).map rawStep) :=
  V19SelectProofCommands.one input (V19SelectProofCommands.h (f := fun _ => false)
    input (literal input [false]) Q)

theorem rail {w : ∀ x, Steps (q x)} (input : Fits r u) (Q : Computes r u (digits q))
    (V : Commands r u (fun x => (w x).map rawStep)) :
    Commands r u (fun x => (prepareWord (w x)).map rawStep) ∧
    Commands r u (fun x => (readWord (w x)).map rawStep) := by
  have H := hadamard input Q
  have B := reverse (w := w) input V
  have F := V19SelectProofControl.emit (ops := w) input Q V
  have R := V19SelectProofControl.emit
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
end OwfCommit.V19BridgeProofRail
