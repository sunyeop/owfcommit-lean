import V19CircuitProofTable
import V19RoutineProofWidth

/-! Floor division, remainder and indexed sums by a single finite program, including empty ranges. -/
namespace OwfCommit.V19RoutineProofSum

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a b n p q : X → ℕ} {u : X → Word}

theorem logTwo (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => Nat.clog 2 (a x)) := by
  apply (V19RoutineProofDiv.log input A).output
  intro x
  simp only [digits,WidthProgram.log_result]

theorem floor_rule (a b : ℕ) : (WidthProgram.ceiling (a+1) b).1 - 1 = a/b := by
  rw [WidthProgram.ceiling_result,Nat.ceilDiv_eq_add_pred_div,show a+1+b-1 = a+b by omega]
  by_cases h : b = 0
  · simp [h]
  rw [Nat.add_div_right a (by omega : 0 < b),Nat.add_sub_cancel]

theorem floor (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => a x / b x) := by
  have step := V19RoutineProofDiv.ceiling input (plus input A (number input 1)) B
  apply (minus input step (number input 1)).output
  intro x
  exact congrArg ones (floor_rule _ _)

theorem modulo (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Computes r u (digits fun x => a x % b x) := by
  apply (minus input A (times input B (floor input A B))).output
  intro x
  apply congrArg ones
  exact (congrArg (fun t => t - b x * (a x / b x)) (Nat.mod_add_div (a x) (b x)).symm).trans
    (Nat.add_sub_cancel _ _)

theorem testLt (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (P : Computes r u (digits p)) (Q : Computes r u (digits q)) :
    Computes r u (digits fun x => if a x < b x then p x else q x) := by
  apply (selectWord input (minus input B A) P Q).output
  intro x
  simp only [digits,show 0 < b x - a x ↔ a x < b x by omega]
  split <;> rfl

theorem sum (input : Fits r u) (N : Computes r u (digits n)) {f : ∀ x, Fin (n x) → ℕ}
    (body : Computes (source n r) (extended n u) (digits fun i => f i.1 i.2)) :
    Computes r u (digits fun x => ∑ i, f x i) := by
  have A := V19RoutineProofTable.table (f := fun x i => ones (f x i)) input N body
  apply (A.seq (V19RoutineProofLength.length (fits_of_computes A input))).output
  intro x
  simp [digits,List.length_flatMap,ones,← List.ofFn_eq_map,List.sum_ofFn]

theorem numEq {g : X → ℕ} (A : Computes r u (digits a)) (e : ∀ x, a x = g x) :
    Computes r u (digits g) :=
  A.output fun x => congrArg ones (e x)

end OwfCommit.V19RoutineProofSum
