import OwfCommit.Arguments.Implementation.Rail
import OwfCommit.Opening.TerminalCircuit.Uniform

/-! Select a complete terminal arm with one computed Boolean test, including dependent label and predicate queries. -/
namespace OwfCommit.ArgumentImplementationFork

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
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open TerminalCircuitUniform (Generated)
open TerminalCircuitArm (Arm)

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
end OwfCommit.ArgumentImplementationFork
