import OwfCommit.Strings.External.PositiveArm

/-!
# Bounding the squared string gap by nonnegative coordinate scores

For each committed state, apply Cauchy–Schwarz to the sum of the signed
changes from measuring successive coordinates. This costs a factor equal
to the length. Averaging over the transcript and retained state introduces
no further factor, even for an empty message or a branch of zero weight.
-/
namespace OwfCommit.LengthPositive

open Matrix ProverInstruments
open StringCommitment (Sender Row test slot arm arm_sum Result gap committed)
open NPStreamGraphScore (scoreMean)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2800

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)

/-- For a fixed transcript, control word and quantum state, sum the
individual squared-gap bounds after applying Cauchy–Schwarz. -/
theorem test_square (x : Row) (ρ : State (2^A.width n)) :
    ((test P A n x ρ).signedGap P n)^2 ≤
      2 * (m n : ℝ) * ∑ i, positive P A n x ρ i := by
  let f := fun i : Fin (m n) =>
    (arm P A n x i).score P n (slot P n i.val x.1) false ρ.density -
      (arm P A n x i).score P n (slot P n i.val x.1) true ρ.density
  have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m n)))) (f := f)
  rw [Finset.card_univ,Fintype.card_fin] at cs
  have h : (∑ i, (f i)^2) ≤ 2 * ∑ i, positive P A n x ρ i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => arm_square P A n x ρ i
  rw [← arm_sum P A n x ρ]
  exact (cs.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq (by ring)

private theorem weighted {X I : Type} [Fintype I] (s : Finset X)
    (w f : X → ℝ) (p : I → X → ℝ) (L : ℝ) (nonneg : ∀ z, 0 ≤ w z)
    (one : ∑ z ∈ s, w z = 1) (h : ∀ z, (f z)^2 ≤ L * ∑ i, p i z) :
    (∑ z ∈ s, w z * f z)^2 ≤ L * ∑ i, ∑ z ∈ s, w z * p i z := by
  let g := ∑ z ∈ s, w z * f z
  have lower (z : X) :
      2*g*(w z * f z) - g^2*w z ≤ L * ∑ i, w z * p i z := by
    calc
      _ = w z * (2*g*f z - g^2) := by ring
      _ ≤ w z * (L * ∑ i, p i z) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f z - g),h z]) (nonneg z)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have H := Finset.sum_le_sum (s := s) (fun z _ => lower z)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,one,← Finset.mul_sum,
    Finset.sum_comm] at H
  refine le_trans (le_of_eq ?_) H
  unfold g
  ring

theorem mean_square {X I : Type} [Fintype I] (μ : PMF X) (fin : μ.support.Finite)
    (f : X → ℝ) (p : I → X → ℝ) (L : ℝ)
    (h : ∀ z, (f z)^2 ≤ L * ∑ i, p i z) :
    (scoreMean μ f)^2 ≤ L * ∑ i, scoreMean μ (p i) := by
  have zero (x : X) (miss : x ∉ fin.toFinset) : μ x = 0 :=
    not_ne_iff.mp fun ne => miss (fin.mem_toFinset.mpr ((PMF.mem_support_iff μ x).mpr ne))
  have total : ∑ z ∈ fin.toFinset, (μ z).toReal = 1 := by
    have t : ∑ z ∈ fin.toFinset, μ z = 1 := (tsum_eq_sum zero).symm.trans μ.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ => μ.apply_ne_top i),t,ENNReal.toReal_one]
  have formula (g : X → ℝ) :
      scoreMean μ g = ∑ z ∈ fin.toFinset, (μ z).toReal * g z := by
    apply tsum_eq_sum
    intro z miss
    simp [zero z miss]
  simp only [formula]
  exact weighted fin.toFinset (fun z => (μ z).toReal) f p L (fun _ => ENNReal.toReal_nonneg)
    total h

/-- Average the pointwise estimate over the actual commitment experiment. -/
theorem gap_square :
    (gap P A n)^2 ≤ 2 * (m n : ℝ) *
      ∑ i : Fin (m n), scoreMean (committed P A n) (fun z => positive P A n z.1 z.2 i) := by
  have fin : (committed P A n).support.Finite := TerminalCircuitPaths.finite _ _ [] _
  exact mean_square (committed P A n) fin (fun z => (test P A n z.1 z.2).signedGap P n)
    (fun i z => positive P A n z.1 z.2 i) (2 * (m n : ℝ))
    (fun z => test_square P A n z.1 z.2)

end
end OwfCommit.LengthPositive
