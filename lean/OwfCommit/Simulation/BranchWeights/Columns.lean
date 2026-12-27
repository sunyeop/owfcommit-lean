import OwfCommit.Simulation.BranchWeights.Tree

/-! Expand the composed physical word only on its initialized columns.
Each occupied output label stores the fair draw and all fine outcomes. -/
namespace OwfCommit.SimulationBranchColumns

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open RoundSchedulePlan (Plan pad)
open SimulationBranchSpec (Realization finish start)
open SimulationBranchTree (traces length_outcome outcome_injective selected)
open VerifierInputWalk (Steps)
open MeasuredGateError (kraus)
open AdaptivePath (Tree)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {d c k t : ℕ} {W : PhysicalWorkspace.Program d}
    {P : Bits c → Plan d k} (R : Realization W P t)

private def tail (i : ℕ) : Steps W.q :=
  ((List.finRange t).drop i).flatMap R.step ++ R.done

private theorem tail_eq {i : ℕ} (h : i < t) :
    tail R i = R.step ⟨i,h⟩ ++ tail R (i+1) := by
  unfold tail
  rw [List.drop_eq_getElem_cons (show i < (List.finRange t).length by simpa using h)]
  simp only [List.getElem_finRange,List.flatMap_cons,List.append_assoc]
  rfl

private theorem advance (x : Bits c) (n : ℕ) (h : List (Bits k))
    (len : h.length + n = t) :
    run (tail R h.length) * ProverResponseLaw.insert (R.f x h) =
      ∑ p : (traces (P x) n h).Path,
        ProverResponseLaw.insert (finish W (R.labels x ((traces (P x) n h).outcome p))) *
          (traces (P x) n h).product p := by
  induction n generalizing h with
  | zero =>
    have endHist : h.length = t := len
    have term : tail R h.length = R.done := by
      rw [tail,endHist,List.drop_eq_nil_of_le (by simp)]
      rfl
    rw [term,R.done_eq x h endHist,traces]
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    simp only [Tree.outcome,Tree.product,Matrix.mul_one]
  | succ n ih =>
    have lt : h.length < t := by omega
    have next (b : Bits k) : (h ++ [b]).length + n = t := by
      rw [List.length_append,List.length_singleton]
      omega
    have resume (b : Bits k) := ih (h ++ [b]) (next b)
    simp only [List.length_append,List.length_singleton] at resume
    rw [tail_eq R lt,run_append,Matrix.mul_assoc,R.step_eq x h lt,traces]
    cases word : (P x).word h with
    | none => exact resume (fun _ => false)
    | some V =>
      let b := fun i : Fin (2^V.env) => pad k ((basis V.env).symm i)
      let T := fun i => traces (P x) n (h ++ [b i])
      change _ * (∑ i : Fin (2^V.env), ProverResponseLaw.insert (R.f x (h ++ [b i])) *
        kraus d (2^V.env) V.columns i) = ∑ _ : (i : Fin (2^V.env)) × (T i).Path, _
      rw [Fintype.sum_sigma,Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Matrix.mul_assoc, resume (b i),Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Matrix.mul_assoc]
      rfl

abbrev Path (P : Bits c → Plan d k) (t : ℕ) :=
  (x : Bits c) × (traces (P x) t []).Path

def history (p : Path P t) := (traces (P p.1) t []).outcome p.2

theorem length_history (p : Path P t) : (history p).length = t := by
  simpa only [history,List.length_nil,Nat.zero_add] using length_outcome (P p.1) t [] p.2

def index : Path P t ↪ Fin (2^W.bits) where
  toFun p := R.labels p.1 (history p)
  inj' := by
    rintro ⟨x,p⟩ ⟨y,q⟩ eq
    obtain ⟨same,finalEq⟩ := R.labels_inj x y _ _ (length_history (P := P) (t := t) ⟨x,p⟩)
      (length_history (P := P) (t := t) ⟨y,q⟩) eq
    subst y
    have paths : p = q := outcome_injective (P x) (R.fits x) t [] (by simp) finalEq
    subst q
    rfl

theorem flag_index (p : Path P t) :
    (PermutationDecoder.binary W.bits).symm (index R p) ⟨0,W.positive⟩ = (P p.1).accept (history p) :=
  R.flag p.1 _ (length_history p)

def amplitude (p : Path P t) : Operator d :=
  (invSqrtTwo^c : ℂ) • (traces (P p.1) t []).product p.2

def success (p : Path P t) : Operator d :=
  (invSqrtTwo^c : ℂ) • selected (P p.1) (traces (P p.1) t []) p.2

theorem success_eq (p : Path P t) :
    success p = if (P p.1).accept (history p) then amplitude p else 0 := by
  simp [success,amplitude,history,selected,smul_ite]

theorem forward :
    run W.forward * ProverResponseLaw.insert (start W) =
      ∑ p : Path P t, ProverResponseLaw.insert (finish W (index R p)) * amplitude p := by
  have assembled : W.forward = R.init ++ tail R 0 := by
    rw [R.forward_eq,List.append_assoc]
    rfl
  rw [assembled,run_append,Matrix.mul_assoc,R.start_eq,Matrix.mul_sum,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  have hx := advance R x t [] (by simp)
  rw [List.length_nil] at hx
  rw [Matrix.mul_smul,hx,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact (Matrix.mul_smul ..).symm

end
end OwfCommit.SimulationBranchColumns
