import V19BridgeProofRail
import V19LastProofUniform

/-! Select a complete terminal arm with one computed Boolean test, including dependent label and predicate queries. -/
namespace OwfCommit.V19BridgeProofFork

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
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open V19LastProofUniform (Generated)
open V19LastProofArm (Arm)

variable {X : Type} {p r : X → ℕ} {u : X → Word} {b : X → Prop} [DecidablePred b]
  {a : ∀ i, Arm (p i)}

theorem split (input : Fits r u) (test : Checks r u b)
    (left : Generated (fun i : {i // b i} => r i.val) (fun i => u i.val) (fun i => a i.val))
    (right : Generated (fun i : {i // ¬ b i} => r i.val) (fun i => u i.val) (fun i => a i.val)) :
    Generated r u a := by
  refine ⟨branch input test left.q right.q, branch input test left.spare right.spare,
    branch input test left.flags right.flags, branch input test left.full right.full,
    branch input test left.turn right.turn, branch input test left.read right.read, ?_, ?_, ?_⟩
  · intro Y σ w j h U J
    let l : {i // b (σ i)} → Y := Subtype.val
    let v : {i // ¬ b (σ i)} → Y := Subtype.val
    exact branch (P := fun y => b (σ y)) h (U.seq (test.restrict σ))
      (left.mark (fun i : {i // b (σ i)} => ⟨σ i.val,i.property⟩) (fun i => j i.val)
        (h.restrict l) (U.restrict l) (J.restrict l))
      (right.mark (fun i : {i // ¬ b (σ i)} => ⟨σ i.val,i.property⟩) (fun i => j i.val)
        (h.restrict v) (U.restrict v) (J.restrict v))
  · intro Y σ w j h U J
    let l : {i // b (σ i)} → Y := Subtype.val
    let v : {i // ¬ b (σ i)} → Y := Subtype.val
    exact branch (P := fun y => b (σ y)) h (U.seq (test.restrict σ))
      (left.label (fun i : {i // b (σ i)} => ⟨σ i.val,i.property⟩) (fun i => j i.val)
        (h.restrict l) (U.restrict l) (J.restrict l))
      (right.label (fun i : {i // ¬ b (σ i)} => ⟨σ i.val,i.property⟩) (fun i => j i.val)
        (h.restrict v) (U.restrict v) (J.restrict v))
  · intro Y σ w j z h U J Z
    let l : {i // b (σ i)} → Y := Subtype.val
    let v : {i // ¬ b (σ i)} → Y := Subtype.val
    exact branch (P := fun y => b (σ y)) h (U.seq (test.restrict σ))
      (left.accept (fun i : {i // b (σ i)} => ⟨σ i.val,i.property⟩) (fun i => j i.val) (fun i => z i.val)
        (h.restrict l) (U.restrict l) (J.restrict l) (Z.restrict l))
      (right.accept (fun i : {i // ¬ b (σ i)} => ⟨σ i.val,i.property⟩) (fun i => j i.val) (fun i => z i.val)
        (h.restrict v) (U.restrict v) (J.restrict v) (Z.restrict v))

theorem relabel {a' : ∀ i, Arm (p i)} (h : Generated r u a) (eq : ∀ i, a i = a' i) :
    Generated r u a' := (funext eq : a = a') ▸ h

theorem empty (input : Fits r u) : Commands r u (fun _ => []) :=
  literal input (serial encodeStep [])

end
end OwfCommit.V19BridgeProofFork
