import InstrumentComposition

/-! The root recorder measures a label in a fresh trial and reverses the
trial before repair. The analytical measurement groups outside strings into
one outcome. It preserves coherence within this outcome. -/
namespace OwfCommit.GroupedRepair

open ClassicalInteraction Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {d r : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]

private def select (read : Fin d → Y) (y : Y) : Operator d :=
  diagonal (fun i => if read i = y then 1 else 0)

def projector (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y) : Operator d :=
  (U : Operator d)ᴴ * select read y * (U : Operator d)

omit [Fintype Y] in
private theorem select_sq (read : Fin d → Y) (y : Y) :
    select read y * select read y = select read y := by
  rw [select, diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : read i = y <;> simp [h]

omit [Fintype Y] in
private theorem select_star (read : Fin d → Y) (y : Y) : (select read y)ᴴ = select read y := by
  rw [select,diagonal_conjTranspose]
  congr 1
  ext i
  by_cases h : read i = y <;> simp [h]

private theorem select_total (read : Fin d → Y) : ∑ y, select read y = 1 := by
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp [select,Matrix.sum_apply]
  · simp [select,Matrix.sum_apply,diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]

omit [Fintype Y] in
private theorem gram (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y) : (projector U read y)ᴴ * projector U read y = projector U read y := by
  rw [projector,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,conjTranspose_conjTranspose,select_star]
  calc
    _ = (U : Operator d)ᴴ * (select read y * ((U : Operator d)*(U : Operator d)ᴴ) * select read y) * (U : Operator d) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [show (U : Operator d)*(U : Operator d)ᴴ = 1 from Unitary.coe_mul_star_self U,
      Matrix.mul_one,select_sq]

def measure (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) : Instrument Y d where
  rank _ := 1
  kraus y _ := projector U read y
  complete := by
    change (∑ y, ∑ _ : Fin 1, (projector U read y)ᴴ * projector U read y) = 1
    simp only [Fintype.sum_unique,gram]
    unfold projector
    rw [← Finset.sum_mul,← Finset.mul_sum,select_total,Matrix.mul_one]
    exact Unitary.coe_star_mul_self U

theorem measure_branch (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y)
    (ρ : JointOperator d r) :
    (measure U read).branch y ρ =
      let A := extendReference d r (projector U read y)
      A * ρ * Aᴴ := by
  change (∑ _ : Fin 1, _) = _
  rw [Fintype.sum_unique]
  rfl

private theorem measure_trace (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y)
    (ρ : JointOperator d r) :
    ((measure U read).branch y ρ).trace = (extendReference d r (projector U read y) * ρ).trace := by
  rw [measure_branch,Matrix.trace_mul_cycle]
  let P := projector U read y
  change (((P ⊗ₖ (1 : Operator r))ᴴ * (P ⊗ₖ (1 : Operator r))) * ρ).trace = _
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,show Pᴴ * P = P from gram U read y]
  rfl

theorem fiber_trace {Z : Type} [Fintype Z] [DecidableEq Z] (U : unitaryGroup (Fin d) ℂ)
    (read : Fin d → Y) (coarse : Y → Z) (z : Z) (ρ : JointOperator d r) :
    ((measure U (coarse ∘ read)).branch z ρ).trace =
      ∑ y, if coarse y = z then ((measure U read).branch y ρ).trace else 0 := by
  have hs : select (coarse ∘ read) z = ∑ y ∈ Finset.univ.filter (fun y => coarse y = z), select read y := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [select,Matrix.sum_apply]
    · simp [select,Matrix.sum_apply,h]
  have hP : projector U (coarse ∘ read) z =
      ∑ y ∈ Finset.univ.filter (fun y => coarse y = z), projector U read y := by
    unfold projector
    rw [hs,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [measure_trace]
  rw [hP,map_sum,Matrix.sum_mul,Matrix.trace_sum,Finset.sum_filter]

/-- The kept labels include failure and every string on the candidate list.
    The single extra label is the joint outside event. -/
def group (keep : Y → Bool) (y : Y) : Option Y := if keep y then some y else none

omit [Fintype Y] in
private theorem project_some (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y)
    (keep : Y → Bool) (y : Y) :
    projector U (group keep ∘ read) (some y) = if keep y then projector U read y else 0 := by
  have sel : select (group keep ∘ read) (some y) = if keep y then select read y else 0 := by
    ext i j : 1
    by_cases he : i = j
    · subst j
      by_cases hy : read i = y
      · cases h : keep y <;> simp [select,group,hy,h]
      · cases h : keep y <;> cases hi : keep (read i) <;> simp [select,group,hi,hy]
    · cases h : keep y <;> simp [select,he]
  unfold projector
  rw [sel]
  cases h : keep y <;> simp

private theorem branch_some (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y)
    (keep : Y → Bool) (y : Y) (ρ : JointOperator d r) :
    (measure U (group keep ∘ read)).branch (some y) ρ =
      if keep y then (measure U read).branch y ρ else 0 := by
  simp only [measure_branch,project_some]
  cases h : keep y <;> simp

/-- Apply the repair and the original continuation on the measured state.
    The saved estimate, other verifier controls and cutoff can be fixed
    before choosing the observed projector. -/
def repaired {Z : Type} [Fintype Z] [DecidableEq Z] (U : unitaryGroup (Fin d) ℂ)
    (read : Fin d → Z) (fix : Operator d → Instrument Unit d) (z : Z) (ρ : JointOperator d r) :=
  (fix (projector U read z)).branch () ((measure U read).branch z ρ)

theorem kept_state (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (keep : Y → Bool)
    (fix : Operator d → Instrument Unit d) (y : Y) (ρ : JointOperator d r) :
    repaired U (group keep ∘ read) fix (some y) ρ =
      if keep y then repaired U read fix y ρ else 0 := by
  simp only [repaired,project_some,branch_some]
  cases h : keep y <;> simp [InstrumentComposition.branch_zero]

private def prob {Z : Type} [Fintype Z] (I : Instrument Z d) (z : Z) (ρ : JointOperator d r) : ℝ :=
  (I.branch z ρ).trace.re

private theorem sum_prob {Z : Type} [Fintype Z] (I : Instrument Z d) (ρ : JointOperator d r) :
    ∑ z, prob I z ρ = ρ.trace.re := by
  simpa only [prob,Complex.re_sum] using congrArg Complex.re (I.sum_branch_trace ρ)

private theorem nonneg {Z : Type} [Fintype Z] (I : Instrument Z d) (z : Z)
    {ρ : JointOperator d r} (hp : ρ.PosSemidef) : 0 ≤ prob I z ρ :=
  (Complex.nonneg_iff.mp (I.branch_pos z hp).trace_nonneg).1

private theorem outside_trace (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (k : Y → Bool)
    (ρ : JointOperator d r) :
    prob (measure U (group k ∘ read)) none ρ = ∑ y, if k y then 0 else prob (measure U read) y ρ := by
  let fine := measure U read
  let coarse := measure U (group k ∘ read)
  have same (y : Y) : prob coarse (some y) ρ = if k y then prob fine y ρ else 0 := by
    simp only [prob,coarse,fine,branch_some]; cases k y <;> simp
  have total := (sum_prob coarse ρ).trans (sum_prob fine ρ).symm
  rw [Fintype.sum_option] at total
  simp_rw [same] at total
  have split : ∑ y, prob fine y ρ = (∑ y, if k y then prob fine y ρ else 0) +
      ∑ y, if k y then 0 else prob fine y ρ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun y _ => by cases k y <;> simp)
  change prob coarse none ρ = _
  rw [split] at total
  linarith only [total]

def score {Z : Type} [Fintype Z] [DecidableEq Z] (U : unitaryGroup (Fin d) ℂ)
    (read : Fin d → Z) (fix : Operator d → Instrument Unit d) (guess : Instrument Bool d)
    (ρ : JointOperator d r) := ∑ z, prob guess true (repaired U read fix z ρ)

/-- On a fixed history the grouping can increase the guessing probability by
    at most the actual outside mass. Both processes start with the same
    unnormalized state after estimation, including its untouched reference. -/
theorem grouped_loss (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (k : Y → Bool)
    (fix : Operator d → Instrument Unit d) (guess : Instrument Bool d)
    (ρ : JointOperator d r) (hp : ρ.PosSemidef) :
    score U (group k ∘ read) fix guess ρ - score U read fix guess ρ ≤
      ∑ y, if k y then 0 else ((measure U read).branch y ρ).trace.re := by
  let fine := measure U read
  let coarse := measure U (group k ∘ read)
  let after := repaired U (group k ∘ read) fix none ρ
  have hpos : after.PosSemidef := Instrument.branch_pos _ _ (coarse.branch_pos none hp)
  have trace : after.trace.re = prob coarse none ρ := by
    simpa only [after,repaired,prob,Fintype.sum_unique] using
      sum_prob (fix (projector U (group k ∘ read) none)) (coarse.branch none ρ)
  have ho : prob guess true after ≤ prob coarse none ρ := by
    have h := sum_prob guess after
    rw [Fintype.sum_bool,trace] at h
    linarith only [h,nonneg guess false hpos]
  have hs : (∑ y, prob guess true (repaired U (group k ∘ read) fix (some y) ρ)) ≤
      ∑ y, prob guess true (repaired U read fix y ρ) := by
    apply Finset.sum_le_sum
    intro y _
    rw [kept_state]
    cases k y
    · simpa only [Bool.false_eq_true,ite_false,prob,InstrumentComposition.branch_zero,Matrix.trace_zero,
        Complex.zero_re,repaired,fine] using nonneg guess true ((fix _).branch_pos () (fine.branch_pos y hp))
    · simp
  unfold score
  rw [Fintype.sum_option]
  have h := ho.trans_eq (outside_trace U read k ρ)
  change prob guess true after + _ - _ ≤ ∑ y, if k y then 0 else prob (measure U read) y ρ
  linarith only [hs,h]

end
end OwfCommit.GroupedRepair
