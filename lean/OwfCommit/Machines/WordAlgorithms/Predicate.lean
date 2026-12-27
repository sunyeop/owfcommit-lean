import OwfCommit.Protocol.HonestImplementation.Bits

/-! Finite case distinctions with the branch hypotheses available during verification. -/
namespace OwfCommit.WordAlgorithmPredicate

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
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
  apply WordAlgorithmChoose.choose input (toCount A)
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

end OwfCommit.WordAlgorithmPredicate
