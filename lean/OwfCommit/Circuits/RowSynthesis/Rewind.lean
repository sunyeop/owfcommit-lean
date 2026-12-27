import OwfCommit.Circuits.RowSynthesis.Polar
import OwfCommit.Circuits.RowSynthesis.Decision

/-! A finite, majority-controlled substitute for the CHV inverse square
root. It acts on the prepared column and uses the same two reflections
in every probe. Rejected probe histories need not be renormalized. -/
namespace OwfCommit.RowSynthesisRewind

open Matrix ClassicalInteraction EstimateConcentrationSpectrum
open RowSynthesisPolar RowSynthesisSpectral RowSynthesisProbe RowSynthesisBank
open RowSynthesisDecision RowSynthesisMoments
open scoped Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 600000

variable {A : Type} [Fintype A] [DecidableEq A] {d n : ℕ}

def filterOp (L : Pair A d) (n : ℕ) :=
  transform (Matrix.blockDiagonal L.oracle) (fair A Bool) (@majority n)

def clean (L : Pair A d) (n : ℕ) := filterOp L n * L.J

def vote (n : ℕ) (x : ℝ) := response (@majority n) x

variable (L : Pair A d)

theorem hermitian (n : ℕ) : (filterOp L n)ᴴ = filterOp L n := by
  simp only [filterOp,transform,marked,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, Matrix.mul_assoc]

theorem action (n : ℕ) {x : ℝ} (Y : Matrix A (Fin d) ℂ)
    (h : L.signal * Y = x • Y) : filterOp L n * Y = vote n x • Y :=
  transform_eigen _ _ (block_herm _ L.oracle_herm) (block_gram _ L.oracle_unit)
    fair_gram _ x Y (by rw [L.compressed,h])

theorem error_eigen (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (Y : Operator d)
    (e : L.gram * Y = x • Y) :
    let s := Real.sqrt x
    let D := clean L n - L.polar
    Dᴴ * D * Y = (((1+s)/2) * (vote n s-1)^2 + ((1-s)/2) * (vote n (-s)+1)^2) • Y := by
  let s := Real.sqrt x
  let V := filterOp L n
  let D := clean L n - L.polar
  let P := (L.J + L.polar) * Y
  let M := (L.J - L.polar) * Y
  let p := vote n s
  let m := vote n (-s)
  have pp : V * P = p • P := action L n _ (L.plus hx Y e)
  have mm : V * M = m • M := action L n _ (L.minus hx Y e)
  have root : L.root * Y = s • Y := sqrt_eigen L.positive.posSemidef hx Y e
  have dp : Dᴴ * P = ((p-1)*(1+s)) • Y := by
    change (V * L.J - L.polar)ᴴ * P = _
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,
      show Vᴴ = V from hermitian L n, Matrix.mul_assoc,pp, Matrix.mul_smul]
    unfold P
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_add,L.iso,L.overlap,
      L.overlap_rev, L.polar_iso,Matrix.add_mul,Matrix.add_mul, Matrix.one_mul,root]
    module
  have dm : Dᴴ * M = ((m+1)*(1-s)) • Y := by
    change (V * L.J - L.polar)ᴴ * M = _
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,
      show Vᴴ = V from hermitian L n, Matrix.mul_assoc,mm, Matrix.mul_smul]
    unfold M
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_sub,L.iso,L.overlap,
      L.overlap_rev, L.polar_iso,Matrix.sub_mul,Matrix.sub_mul, Matrix.one_mul,root]
    module
  have split : D * Y = ((p-1)/2) • P + ((m+1)/2) • M := by
    have j : L.J * Y = (1/2:ℝ) • (P+M) := by
      unfold P M
      rw [Matrix.add_mul, Matrix.sub_mul]
      module
    have v : L.polar * Y = (1/2:ℝ) • (P-M) := by
      unfold P M
      rw [Matrix.add_mul,Matrix.sub_mul]
      module
    change (V * L.J - L.polar) * Y = _
    rw [Matrix.sub_mul, Matrix.mul_assoc,j,v,Matrix.mul_smul,Matrix.mul_add,pp,mm]
    module
  change Dᴴ * D * Y = (((1+s)/2)*(p-1)^2+((1-s)/2)*(m+1)^2) • Y
  rw [Matrix.mul_assoc,split,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,dp,dm]
  module

theorem gram_le_one : (1-L.gram).PosSemidef := by
  have pos := Matrix.posSemidef_conjTranspose_mul_self (1-L.P)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,L.herm,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,L.proj,sub_self,sub_zero] at pos
  have h := pos.conjTranspose_mul_mul_same L.J
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,L.iso] at h
  exact h

def precision (n : ℕ) (δ : ℝ) := (2 * (n:ℝ)⁻¹) / δ

theorem vote_error {δ x : ℝ} (hn : 0 < n) (pos : 0 < δ) (lo : δ ≤ x) (hi : x ≤ 1) :
    let s := Real.sqrt x
    ((1+s)/2)*(vote n s-1)^2+((1-s)/2)*(vote n (-s)+1)^2 ≤ (precision n δ)^2 := by
  let s := Real.sqrt x
  have sp : 0 < s := Real.sqrt_pos.2 (pos.trans_le lo)
  have su : s ≤ 1 := Real.sqrt_le_one.mpr hi
  have sq : s^2 = x := Real.sq_sqrt (pos.le.trans lo)
  have p : |vote n s-1| ≤ precision n δ := by
    apply (le_div_iff₀ pos).mpr
    refine (mul_le_mul_of_nonneg_left (lo.trans_eq sq.symm) (abs_nonneg _)).trans ?_
    exact majority_error hn ⟨by linarith,su⟩ _ (Or.inl ⟨rfl,sp⟩)
  have m : |vote n (-s)+1| ≤ precision n δ := by
    apply (le_div_iff₀ pos).mpr
    refine (mul_le_mul_of_nonneg_left (lo.trans_eq sq.symm) (abs_nonneg _)).trans ?_
    rw [← neg_sq s, ← sub_neg_eq_add]
    exact majority_error hn ⟨by linarith,by linarith⟩ _ (Or.inr ⟨rfl,neg_neg_of_pos sp⟩)
  have p' := sq_le_sq.mpr (p.trans (le_abs_self _))
  have m' := sq_le_sq.mpr (m.trans (le_abs_self _))
  exact (add_le_add (mul_le_mul_of_nonneg_left p' (show 0 ≤ (1+s)/2 by positivity))
    (mul_le_mul_of_nonneg_left m' (show 0 ≤ (1-s)/2 by linarith))).trans_eq (by ring)

theorem error_gram {δ : ℝ} (hn : 0 < n) (pos : 0 < δ)
    (lo : (L.gram - δ • (1:Operator d)).PosSemidef) :
    (clean L n - L.polar)ᴴ * (clean L n - L.polar) ≤
      (precision n δ)^2 • (1:Operator d) := by
  let R := spectral L.gram L.positive.posSemidef.isHermitian
  apply axis_bound R
  intro i
  have h := bound_below R lo i
  exact ⟨_,error_eigen L n (pos.le.trans h) _ (R.eigen i),
    vote_error hn pos h (value_le R (gram_le_one L) i)⟩

/-- Dimension-free error of the clean probe block. All other outputs
can be assigned to the abort branch. -/
theorem error {δ : ℝ} (hn : 0 < n) (pos : 0 < δ)
    (lo : (L.gram - δ • (1:Operator d)).PosSemidef) :
    ‖clean L n - L.polar‖ ≤ precision n δ := by
  exact (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ precision n δ by unfold precision; positivity)).mp
    (norm_of_gram (sq_nonneg _) (error_gram L hn pos lo))

end
end OwfCommit.RowSynthesisRewind
