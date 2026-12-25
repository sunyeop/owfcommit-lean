import V19ClosingProofGuard
import V19ClosingProofPhase
import V19ClosingProofObserver
import V19EndProofEffects

/-! The serialized readout distinguishes rejection from a successful
all-zero word. Each requested bit and the final answer come from the
same observer query on the specified physical output coordinate. -/
namespace OwfCommit.V19ClosingProof
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofSlice
open V19RoutineProofPair V19RoutineProofBit V19RoutineProofSub V19RoutineProofCompare
open V19RoutineProofRelease (literal)
open V19HonestProofBits (both neg)
open V19RoutineProofPredicate
open V19RoutineProofHistory (History tailPart)
open V19RoutineProofGather (same)
open V19HonestProofCases (Some Bit defaultCase andThen)
open V19HonestProofHeaders (Widths)
open V19HonestProofSlots (slot)
open V19HonestProofPacket (masked masked_data)
open V19FairTapeMachine (WidthCode)
open V19PublicKey V19IndexedWireHash
open HonestOpening TwoPhaseCommitment CopySetup NativeSenderOpening V19OpeningReadout
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


open V19FlowProofSpec (record)
open V19EndProofEffects (answerOf)
open V19UniformSender (Program interpreter width)
open V19FiniteGateSet (basis)
open V19CircuitProofPacket (cat)

private theorem cast_eq {a b : ℕ} (e : a = b) (v : Bits a) :
    List.ofFn ((Equiv.cast (congrArg Bits e)) v) = List.ofFn v := by
  subst b
  rfl

section Single
variable {m : ℕ} {R : PublicStop.Rule} {i : Fin ((V19Grid.schedule I.wire f).copies.count m)}
    {test : OpeningTest} (D : Row (V19Grid.schedule I.wire f) R m i test) (j : Fin test.dim)

theorem payload_eq (positive : 1 ≤ m) :
    record (answerOf D positive j) =
      D.accepted j :: (if D.accepted j then recovered D j else List.replicate (F.width m) false) := by
  cases e : D.accepted j with
  | false => simp only [record,answerOf,D.label_none e,Option.map_none,Option.isSome_none,
      Option.getD_none,List.ofFn_const,Bool.false_eq_true,ite_false]
  | true =>
    obtain ⟨b,x,h⟩ := D.label_some e
    simp only [record,answerOf,recovered,h,Option.map_some,Option.isSome_some,Option.getD_some,
      ite_true]
    exact congrArg (fun w => true :: w) (cast_eq (V19Grid.inputWidth I.wire f m positive) x)

theorem verified_share (ok : D.accepted j = true) :
    D.pick true j = ((M).honestOpening.shareLabels test m).get D.shareIndex j := by
  obtain ⟨b,x,h⟩ := D.label_some ok
  rw [← D.pick_eq,D.label_bit h,h]
  cases b <;> rfl

end Single

section Words
variable {R : PublicStop.Rule} {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
    {test : X → OpeningTest} (D : ∀ x, Row (V19Grid.schedule I.wire f) R (n x) (i x) (test x))
    (j : ∀ x, Fin (test x).dim)

variable (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (D x).transcript))
    (B : Bit r u (fun x => (test x).bit (j x)))
    (V : Computes r u (fun x => (test x).witness (j x)))

include C input N J V in
theorem answer (positive : ∀ x, 1 ≤ n x) (valid : Bit r u (fun x => (D x).accepted (j x))) :
    Computes r u (fun x => record (answerOf (D x) (positive x) (j x))) := by
  have out := label D j input J V valid
  have zeros := uniformBits input (V19HashProofEval.widths C input N).2.1 false
  exact (cat input valid (byBit input valid out zeros)).output (fun _ => (payload_eq ..).symm)

include hf C W input N J T in
theorem chosen (positive : ∀ x, 1 ≤ n x) {a : ∀ x, Bits (F.width (n x))}
    (V₀ : Computes r u (fun x => List.ofFn (a x))) :
    Bit r u (fun x => V19EndProofEffects.chosen (D x) (positive x) (a x)) :=
  target hf C W D input N J T positive V₀

end Words

section Program
variable (H : Program) {i : ∀ x, Fin ((V19Grid.schedule I.wire f).copies.count (n x))}
local notation "R₀" => V19Abort.rule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f
local notation "S" => interpreter.circuit P H

include hf C W in
theorem data (p : ∀ x, V19SenderCollision.Terminal A R₀ (S (n x)) (n x))
    (D : ∀ x, Row A R₀ (n x) (i x) (localTest (S (n x)) P (n x) (p x)))
    (j : ∀ x, Fin (2^(width H (n x)))) (positive : ∀ x, 1 ≤ n x)
    (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits fun x => (i x).val))
    (T : History r u (fun x => (p x).transcript))
    (U : Computes r u (fun x => (p x).control))
    (B : Computes r u (fun x => List.ofFn ((basis (width H (n x))).symm (j x)))) :
    Bit r u (fun x => (D x).accepted (j x)) ∧
    (∀ b : Bool, Bit r u (fun x => (D x).pick b (j x))) ∧
    Bit r u (fun x => phaseBit (D x) (j x)) ∧
    Computes r u (fun x => recovered (D x) (j x)) ∧
    Computes r u (fun x => record (answerOf (D x) (positive x) (j x))) := by
  obtain ⟨bit,word⟩ := observe P H input N T U (j := j) B
  have td : History r u (fun x => (D x).transcript) := by
    have e : (fun x => (D x).transcript) = (fun x => (p x).transcript) :=
      funext fun x => ((D x).transcript_eq (j x)).symm
    rw [e]
    exact T
  have ok := accepted hf C W (test := fun x => localTest (S (n x)) P (n x) (p x)) j input N bit word D td
  exact ⟨ok,fun b => pick D j input J word ok (b := fun _ => b) (literal input [b]),
    phase C W D j input N J word ok,label D j input J word ok,answer C D j input N J word positive ok⟩

end Program
end
end OwfCommit.V19ClosingProof
