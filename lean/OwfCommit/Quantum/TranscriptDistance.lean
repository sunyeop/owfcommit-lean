import OwfCommit.Model.CommitmentGames
import Mathlib.Analysis.Matrix.PosDef

/-!
# Trace distance of views with a classical transcript

Each transcript labels an orthogonal block that can include the receiver's private memory and
a reference. When the conditional state in each block is the same for both bits, the trace
distance of the full views equals the total variation distance of the transcript laws.
-/
namespace OwfCommit.TranscriptDistance

open Matrix
open scoped ENNReal ComplexOrder

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {dim : ℕ}

/-- Each classical transcript is stored in an orthogonal block. The matrix in a block
includes the receiver's whole private system and any reference. -/
noncomputable def weightedBlocks (a : τ → ℝ) (ρ : τ → Operator dim) :
    Matrix (Fin dim × τ) (Fin dim × τ) ℂ :=
  blockDiagonal fun t => (a t : ℂ) • ρ t

private noncomputable def blockBasis (ρ : τ → Operator dim)
    (hpos : ∀ t, (ρ t).PosSemidef) : Matrix (Fin dim × τ) (Fin dim × τ) ℂ :=
  blockDiagonal fun t => ((hpos t).isHermitian.eigenvectorUnitary : Operator dim)

private theorem blockBasis_orthogonal (ρ : τ → Operator dim)
    (hpos : ∀ t, (ρ t).PosSemidef) : (blockBasis ρ hpos)ᴴ * blockBasis ρ hpos = 1 := by
  unfold blockBasis
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]
  exact blockDiagonal_one

private theorem weightedBlocks_diagonalization (a : τ → ℝ) (ρ : τ → Operator dim)
    (hpos : ∀ t, (ρ t).PosSemidef) :
    weightedBlocks a ρ = blockBasis ρ hpos *
      diagonal (fun i : Fin dim × τ => ((a i.2 * (hpos i.2).isHermitian.eigenvalues i.1 : ℝ) : ℂ)) *
      (blockBasis ρ hpos)ᴴ := by
  rw [weightedBlocks, blockBasis, blockDiagonal_conjTranspose,
    ← blockDiagonal_diagonal (fun t i => ((a t * (hpos t).isHermitian.eigenvalues i : ℝ) : ℂ)),
    ← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext t
  conv_lhs => rw [(hpos t).isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, ← Matrix.star_eq_conjTranspose,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  have hd : (a t : ℂ) • (RCLike.ofReal ∘ (hpos t).isHermitian.eigenvalues) =
      fun i => (↑(a t * (hpos t).isHermitian.eigenvalues i) : ℂ) := by
    funext i
    exact (Complex.ofReal_mul _ _).symm
  rw [hd]

private theorem weightedBlocks_pos (a : τ → ℝ) (ρ : τ → Operator dim)
    (hpos : ∀ t, (ρ t).PosSemidef) (ha : ∀ t, 0 ≤ a t) :
    (weightedBlocks a ρ).PosSemidef := by
  rw [weightedBlocks_diagonalization a ρ hpos]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  have h := mul_nonneg (ha i.2) ((hpos i.2).eigenvalues_nonneg i.1)
  exact RCLike.nonneg_iff.mpr ⟨by simpa using h, by simp⟩

/-- The common conditional states are mixed with the transcript laws for the two bits. -/
noncomputable def views (p : Bool → τ → ℝ) (ρ : τ → Operator dim)
    (hp : ∀ b t, 0 ≤ p b t) (hsum : ∀ b, ∑ t, p b t = 1)
    (hpos : ∀ t, (ρ t).PosSemidef) (htrace : ∀ t, (ρ t).trace = 1) : ReceiverViews where
  dim := Fintype.card (Fin dim × τ)
  state b := reindex (Fintype.equivFin _) (Fintype.equivFin _) (weightedBlocks (p b) ρ)
  positive b := (weightedBlocks_pos (p b) ρ hpos (hp b)).submatrix _
  normalized b := by
    change (∑ i, weightedBlocks (p b) ρ ((Fintype.equivFin (Fin dim × τ)).symm i)
      ((Fintype.equivFin (Fin dim × τ)).symm i)) = 1
    rw [(Fintype.equivFin (Fin dim × τ)).symm.sum_comp
      (fun i => weightedBlocks (p b) ρ i i)]
    change (weightedBlocks (p b) ρ).trace = 1
    rw [weightedBlocks, trace_blockDiagonal]
    simp only [trace_smul, htrace, smul_eq_mul, mul_one, ← Complex.ofReal_sum, hsum,
      Complex.ofReal_one]

private theorem sum_abs_eigenvalues_eq_of_charpoly_diagonal
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (spectrum : κ → ℝ)
    (hchar : A.charpoly = (diagonal fun i => (spectrum i : ℂ)).charpoly) :
    (∑ i, |hA.eigenvalues i|) = ∑ j, |spectrum j| := by
  have hroots : A.charpoly.roots = (Finset.univ : Finset κ).val.map (Complex.ofReal ∘ spectrum) := by
    rw [hchar, charpoly_diagonal, Polynomial.roots_prod]
    · simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
      rfl
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (spectrum i : ℂ)
  rw [hA.roots_charpoly_eq_eigenvalues] at hroots
  change (Finset.univ : Finset ι).val.map (Complex.ofReal ∘ hA.eigenvalues) = _ at hroots
  have h := congrArg (fun roots : Multiset ℂ => (roots.map fun z => |z.re|).sum) hroots
  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
    ← Finset.sum_eq_multiset_sum] using h

/-- With common conditional quantum states, the trace distance of the two full views
equals the total variation distance of their transcript laws. -/
theorem traceDistance_views (p : Bool → τ → ℝ) (ρ : τ → Operator dim)
    (hp : ∀ b t, 0 ≤ p b t) (hsum : ∀ b, ∑ t, p b t = 1)
    (hpos : ∀ t, (ρ t).PosSemidef) (htrace : ∀ t, (ρ t).trace = 1) :
    (views p ρ hp hsum hpos htrace).traceDistance =
      ENNReal.ofReal ((∑ t, |p false t - p true t|) / 2) := by
  let v := views p ρ hp hsum hpos htrace
  let a (t : τ) := p false t - p true t
  let spectrum (i : Fin dim × τ) := a i.2 * (hpos i.2).isHermitian.eigenvalues i.1
  let e := Fintype.equivFin (Fin dim × τ)
  have hsub : v.state false - v.state true = reindex e e (weightedBlocks a ρ) := by
    change reindex e e (weightedBlocks (p false) ρ) - reindex e e (weightedBlocks (p true) ρ) = _
    have hblock : weightedBlocks (p false) ρ - weightedBlocks (p true) ρ = weightedBlocks a ρ := by
      rw [weightedBlocks, weightedBlocks, ← blockDiagonal_sub, weightedBlocks]
      congr 1
      funext t
      simp [a, sub_smul]
    rw [← hblock]
    rfl
  have hchar : (v.state false - v.state true).charpoly =
      (diagonal fun i => (spectrum i : ℂ)).charpoly := by
    calc
      _ = (reindex e e (weightedBlocks a ρ)).charpoly :=
        congrArg (fun M : Operator (Fintype.card (Fin dim × τ)) => M.charpoly) hsub
      _ = _ := by
        rw [charpoly_reindex, weightedBlocks_diagonalization a ρ hpos,
          charpoly_mul_comm, ← mul_assoc, blockBasis_orthogonal, one_mul]
  change ENNReal.ofReal ((∑ i, |((v.positive false).isHermitian.sub
    (v.positive true).isHermitian).eigenvalues i|) / 2) = _
  rw [sum_abs_eigenvalues_eq_of_charpoly_diagonal _ spectrum hchar]
  congr 2
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro t _
  have heigen : (∑ i, (hpos t).isHermitian.eigenvalues i) = 1 := by
    have hsumEigen := (hpos t).isHermitian.trace_eq_sum_eigenvalues
    change (ρ t).trace = ∑ i, Complex.ofReal ((hpos t).isHermitian.eigenvalues i) at hsumEigen
    have ht := congrArg Complex.re hsumEigen
    simpa only [htrace, Complex.one_re, Complex.re_sum, Complex.ofReal_re]
      using ht.symm
  simp only [spectrum, abs_mul, abs_of_nonneg ((hpos t).eigenvalues_nonneg _),
    ← Finset.mul_sum, heigen, mul_one, a]

end OwfCommit.TranscriptDistance
