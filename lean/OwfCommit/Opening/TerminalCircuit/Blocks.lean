import OwfCommit.Opening.OpeningTerminalScore

/-! Direct sums for a two-stage opening test. Orthogonality at readout
removes all interference between distinct retained measurement records,
without imposing a condition on coherence inside a record. -/
namespace OwfCommit.TerminalCircuitBlocks

open ClassicalInteraction Matrix EdgeDephasing ProverResponseLaw
open NPLocalOpening (armScore screened)
open CHVBranchTransport (embed)
open NPLocalResponse (select_intertwines)
open scoped Classical
noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000

open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors

structure Probe (d : ℕ) where
  effect : Operator d
  valid : Fin d → Bool
  bit : Fin d → Bool

variable {d q w : ℕ}

def Probe.score (V : Probe d) := armScore V.effect V.valid V.bit

def Probe.filter (V : Probe d) (m a : Bool) (i : Fin d) : Bool :=
  V.valid i && ((m && V.bit i) == a)

theorem Probe.screen (V : Probe d) (m : Bool) (ρ : Operator d) :
    screened V.valid V.bit m ρ = ∑ a : Bool, selection (V.filter m a) ρ := by
  have eq : screened V.valid V.bit m ρ =
      XorHybrid.dephase (fun i => m && V.bit i) (selection V.valid ρ) := by
    cases m
    · ext i j : 1
      simp [screened,XorHybrid.dephase]
    · rfl
  rw [eq,dephase_eq_sum_selection]
  apply Finset.sum_congr rfl
  intro a _
  ext i j : 1
  by_cases hi : (m && V.bit i) = a <;> by_cases hj : (m && V.bit j) = a <;>
    simp [selection,filter,hi,hj]

theorem Probe.expand (V : Probe d) (m : Bool) (A : Matrix (Fin d) (Fin w) ℂ) (σ : Operator w) :
    V.score m (embed A σ) =
      ∑ a : Bool, (V.effect * embed (selectionProjector (V.filter m a) * A) σ).trace.re := by
  rw [score,armScore,screen,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [selection_eq_conjugation]
  simp only [embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem Probe.scale (V : Probe d) (m : Bool) (r : ℝ) (σ : Operator d) :
    V.score m (r • σ) = r * V.score m σ := by
  have eq : screened V.valid V.bit m (r • σ) = r • screened V.valid V.bit m σ := by
    rw [V.screen,V.screen,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [selection_eq_conjugation,selection_eq_conjugation,Matrix.mul_smul,Matrix.smul_mul]
  rw [score,armScore,eq,Matrix.mul_smul,Matrix.trace_smul]
  rw [Complex.smul_re,smul_eq_mul]
  rfl

theorem Probe.restrict (V : Probe d) (W : Probe q) (J : Fin q ↪ Fin d)
    (eq : (insert J)ᴴ * V.effect * insert J = W.effect)
    (legal : ∀ i, V.valid (J i) = W.valid i)
    (labels : ∀ i, V.bit (J i) = W.bit i) (m : Bool) (σ : Operator q) :
    V.score m (embed (insert J) σ) = W.score m σ := by
  rw [score,score,armScore,armScore,OpeningTerminalCoherent.screened_push J _ _ _ _ legal labels,
    embed,← Matrix.mul_assoc V.effect,← Matrix.mul_assoc V.effect,Matrix.trace_mul_comm _ (insert J)ᴴ]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,eq]

theorem embedded (E : Operator d) (J : Fin q ↪ Fin d)
    (A : Matrix (Fin q) (Fin w) ℂ) (σ : Operator w) :
    (E * embed (insert J * A) σ).trace =
      ((insert J)ᴴ * E * insert J * embed A σ).trace := by
  rw [embed,Matrix.conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc E,
    ← Matrix.mul_assoc _ Aᴴ,Matrix.trace_mul_comm _ (insert J)ᴴ]
  simp only [embed,Matrix.mul_assoc]

theorem blockSum {ι : Type} [Fintype ι] {n : ι → ℕ}
    (E : Operator d) (J : ∀ i, Fin (n i) ↪ Fin d)
    (different : ∀ i j, i ≠ j → (insert (J i))ᴴ * E * insert (J j) = 0)
    (A : ∀ i, Matrix (Fin (n i)) (Fin w) ℂ) (σ : Operator w) :
    (E * embed (∑ i, insert (J i) * A i) σ).trace.re =
      ∑ i, ((insert (J i))ᴴ * E * insert (J i) * embed (A i) σ).trace.re := by
  let Y i := insert (J i) * A i
  have diag (i j : ι) (ne : j ≠ i) :
      (E * (Y i * σ * (Y j)ᴴ)).trace = 0 := by
    rw [show Y j = insert (J j) * A j from rfl,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
      ← Matrix.mul_assoc E,← Matrix.mul_assoc _ (A j)ᴴ,Matrix.trace_mul_comm _ (insert (J j))ᴴ]
    simp only [Y,← Matrix.mul_assoc,different j i ne,Matrix.zero_mul,Matrix.trace_zero]
  change (E * ((∑ i, Y i) * σ * (∑ i, Y i)ᴴ)).trace.re = _
  rw [Matrix.sum_mul,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_sum,Matrix.mul_sum,Matrix.mul_sum,Matrix.trace_sum,
    Finset.sum_eq_single i (fun j _ ne => diag i j ne) (by simp)]
  exact congrArg Complex.re (embedded E (J i) (A i) σ)

theorem Probe.blocks {ι : Type} [Fintype ι] {n : ι → ℕ} (V : Probe d) (W : ∀ i, Probe (n i))
    (J : ∀ i, Fin (n i) ↪ Fin d)
    (different : ∀ i j, i ≠ j → (insert (J i))ᴴ * V.effect * insert (J j) = 0)
    (diag : ∀ i, (insert (J i))ᴴ * V.effect * insert (J i) = (W i).effect)
    (legal : ∀ i j, V.valid (J i j) = (W i).valid j)
    (labels : ∀ i j, V.bit (J i j) = (W i).bit j)
    (A : ∀ i, Matrix (Fin (n i)) (Fin w) ℂ) (σ : Operator w) (m : Bool) :
    V.score m (embed (∑ i, insert (J i) * A i) σ) =
      ∑ i, (W i).score m (embed (A i) σ) := by
  simp_rw [Probe.expand]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  apply Finset.sum_congr rfl
  intro a _
  let B i := selectionProjector ((W i).filter m a) * A i
  have eq : selectionProjector (V.filter m a) * (∑ i, insert (J i) * A i) =
      ∑ i, insert (J i) * B i := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact OpeningTerminalCoherent.filter_columns (J i) _ _
      (fun j => by simp only [Probe.filter,legal,labels]) _ _ rfl
  rw [eq,blockSum V.effect J different B σ]
  simp only [diag,B]

end
end OwfCommit.TerminalCircuitBlocks
