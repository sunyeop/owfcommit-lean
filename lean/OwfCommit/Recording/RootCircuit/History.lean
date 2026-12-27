import OwfCommit.Simulation.BranchWeights.Columns
import OwfCommit.Recording.RepairOperations.Local

/-! A plan pulled back on a sender subspace gives an explicit Kraus
family on that subspace, with one label per full measurement history. -/
namespace OwfCommit.RootCircuitHistory

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open MeasuredProgramPlan RepairOperation SimulationBranchTree AdaptivePath
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d D k : ℕ} {X : Type} (P : Plan X D k)

abbrev allSteps := detect P (fun _ => true)

def pathSum (B : X → Operator D) (T : Tree (List (Bits k)) D) :=
  ∑ p : T.Path, (T.product p)ᴴ * B (P.output (T.outcome p)) * T.product p

theorem trace_paths (t : ℕ) (h : List (Bits k)) (B : X → Operator D) :
    eval P t h B = ∑ p : (traces (allSteps P) t h).Path,
      let U := traces (allSteps P) t h
      (U.product p)ᴴ * B (P.output (U.outcome p)) * U.product p := by
  change eval P t h B = pathSum P B (traces (allSteps P) t h)
  induction t generalizing h with
  | zero =>
    rw [eval,traces,pathSum]
    change _ = ∑ _ : Unit, _
    simp [Tree.outcome,Tree.product]
  | succ t ih =>
    rw [eval,traces]
    simp only [allSteps,detect]
    cases status : P.word h with
    | none => exact ih _
    | some V =>
      let T := fun i => traces (allSteps P) t (h ++ [pad k ((basis V.env).symm i)])
      unfold pathSum
      change (∑ _ : Fin (2^V.env), _) = ∑ _ : (i : Fin (2^V.env)) × (T i).Path, _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih,pathSum,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Tree.product,Tree.outcome,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      rfl

variable (e : Fin d ↪ Fin D)

theorem submatrix_as_insert (M : Operator D) :
    M.submatrix e e = (insert e)ᴴ * M * insert e := by
  ext i j : 1
  simp [Matrix.mul_apply,ProverResponseLaw.insert,ite_mul,mul_ite]

theorem gram : (insert e)ᴴ * insert e = 1 := by
  ext i j : 1
  simp [Matrix.mul_apply,ProverResponseLaw.insert,mul_ite,Matrix.one_apply,e.injective.eq_iff,eq_comm]

theorem cutback (K : Operator d) :
    (insert e * K * (insert e)ᴴ).submatrix e e = K := by
  rw [submatrix_as_insert,← Matrix.mul_assoc,← Matrix.mul_assoc,gram,Matrix.one_mul,
    Matrix.mul_assoc,gram,Matrix.mul_one]

variable (t : ℕ)
abbrev tree := traces (allSteps P) t []
abbrev Fine := (tree P t).Path

def label (p : Fine P t) := P.output ((tree P t).outcome p)

def small (p : Fine P t) := ((tree P t).product p).submatrix e e

variable [Fintype X] (I : Instrument X d) (ok : Exact e P t I)

include ok in
theorem small_pull (B : X → Operator d) :
    (∑ p : Fine P t, (small P e t p)ᴴ * B (label P t p) * small P e t p) = ipull I B := by
  have eq := ok (fun x => insert e * B x * (insert e)ᴴ)
  simp only [cutback] at eq
  refine Eq.trans ?_ eq
  rw [trace_paths,submatrix_as_insert,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [small,label,tree,submatrix_as_insert,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

include ok in
theorem small_complete :
    ∑ p : Fine P t, (small P e t p)ᴴ * small P e t p = 1 := by
  simpa only [ipull,Matrix.mul_one,I.complete] using small_pull P e t I ok (fun _ => 1)


end
end OwfCommit.RootCircuitHistory
