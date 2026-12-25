import V19HonestProofBits

/-! Finite case distinctions with the branch hypotheses available during verification. -/
namespace OwfCommit.V19RoutineProofPredicate

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a b : X → ℕ} {u v w : X → Word} {P Q : X → Prop}
    [DecidablePred P] [DecidablePred Q]

abbrev Checks (r : X → ℕ) (u : X → Word) (P : X → Prop) [DecidablePred P] :=
  Computes r u (fun x => [decide (P x)])

theorem transfer (A : Checks r u P) (e : ∀ x, P x ↔ Q x) : Checks r u Q := by
  apply A.output
  intro x
  simp [e x]

theorem branch (input : Fits r u) (A : Checks r u P)
    (Y : On r u v P) (N : On r u v (fun x => ¬ P x)) : Computes r u v := by
  apply V19RoutineProofChoose.choose input (toCount A)
  · exact Computes.restrict Y (fun i : {x // 0 < (decide (P x)).toNat} => ⟨i.val,by
      by_contra h
      have e := i.property
      simp [h] at e⟩)
  · exact Computes.restrict N (fun i : {x // (decide (P x)).toNat = 0} => ⟨i.val,by
      intro h
      have e := i.property
      simp [h] at e⟩)

theorem iteWord (input : Fits r u) (A : Checks r u P)
    (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => if P x then v x else w x) := by
  apply (byBit input A V W).output
  intro x
  simp

theorem natEq (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Checks r u (fun x => a x = b x) := by
  apply (eqWord input A B (literal input [true]) (literal input [false])).output
  intro x
  by_cases h : a x = b x <;> simp [h]

theorem natLt (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Checks r u (fun x => a x < b x) := by
  apply (selectWord input (minus input B A) (literal input [true]) (literal input [false])).output
  intro x
  by_cases h : a x < b x
  · simp [h,show 0 < b x - a x by omega]
  · simp [h,show b x - a x = 0 by omega]

theorem and (input : Fits r u) (A : Checks r u P) (B : Checks r u Q) :
    Checks r u (fun x => P x ∧ Q x) := by
  apply (both input A B).output
  intro x
  simp

theorem not (input : Fits r u) (A : Checks r u P) :
    Checks r u (fun x => ¬ P x) := by
  apply (neg input A).output
  intro x
  simp

end OwfCommit.V19RoutineProofPredicate
