import OwfCommit.Arguments.RelationExecution

/-!
# Trace distance under a common output channel

Pulling an effect back through a quantum channel preserves its acceptance probability.
Applying the same channel to both views therefore cannot increase their trace distance, even
when the output dimension changes.
-/
namespace OwfCommit.OutputChannel

open Matrix RelationExecution
open ArgumentReduction VerifierSimulation
open scoped ComplexOrder ENNReal

noncomputable section

/-- A trace-preserving finite channel can change the dimension of its output register. -/
structure Channel (d e : ℕ) where
  rank : ℕ
  kraus : Fin rank → Matrix (Fin e) (Fin d) ℂ
  complete : ∑ j, (kraus j)ᴴ * kraus j = 1

namespace Channel

variable {d e : ℕ} (C : Channel d e)

/-- Apply the channel to a state without normalizing it. -/
def apply (ρ : Operator d) : Operator e := ∑ j, C.kraus j * ρ * (C.kraus j)ᴴ

/-- Pull an output effect back to the input space. -/
def pullback (T : Operator e) : Operator d := ∑ j, (C.kraus j)ᴴ * T * C.kraus j

theorem apply_pos {ρ : Operator d} (hρ : ρ.PosSemidef) : (C.apply ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => hρ.mul_mul_conjTranspose_same (C.kraus j)

theorem pullback_pos {T : Operator e} (hT : T.PosSemidef) : (C.pullback T).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => hT.conjTranspose_mul_mul_same (C.kraus j)

@[simp] theorem pullback_one : C.pullback 1 = 1 := by
  simp only [pullback, Matrix.mul_one, C.complete]

theorem pullback_sub (T U : Operator e) : C.pullback (T - U) = C.pullback T - C.pullback U := by
  simp only [pullback, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem pullback_complement_pos {T : Operator e} (hT : (1 - T).PosSemidef) :
    (1 - C.pullback T).PosSemidef := by
  simpa only [C.pullback_sub, C.pullback_one] using C.pullback_pos hT

/-- Schrödinger evolution and Heisenberg pullback give the same trace pairing. -/
theorem trace_dual (T : Operator e) (ρ : Operator d) :
    (T * C.apply ρ).trace = (C.pullback T * ρ).trace := by
  rw [apply, pullback, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (T * C.kraus j) ρ (C.kraus j)ᴴ

@[simp] theorem trace_apply (ρ : Operator d) : (C.apply ρ).trace = ρ.trace := by
  simpa only [Matrix.one_mul, C.pullback_one] using C.trace_dual 1 ρ

/-- Both branches of a receiver view undergo the same channel. -/
def mapViews (v : ReceiverViews) (C : Channel v.dim e) : ReceiverViews where
  dim := e
  state b := C.apply (v.state b)
  positive b := C.apply_pos (v.positive b)
  normalized b := (C.trace_apply _).trans (v.normalized b)

theorem testsThrough {outer inner : ReceiverViews} (C : Channel inner.dim outer.dim)
    (hstates : ∀ b, outer.state b = C.apply (inner.state b)) : TestsThrough outer inner := by
  intro T hp hc
  refine ⟨C.pullback T, C.pullback_pos hp, C.pullback_complement_pos hc, ?_⟩
  intro b
  rw [hstates b, C.trace_dual]

theorem traceDistance_mapViews_le (v : ReceiverViews) (C : Channel v.dim e) :
    (mapViews v C).traceDistance ≤ v.traceDistance :=
  (C.testsThrough (outer := mapViews v C) (inner := v) (fun _ => rfl)).distance_le

end Channel

private def discardKraus (d r : ℕ) (a : Fin r) : Matrix (Fin d) (Fin (d * r)) ℂ :=
  fun i j => if j = finProdFinEquiv (i, a) then 1 else 0

/-- Discard the second register of a product basis indexed by `finProdFinEquiv`. -/
def discard (d r : ℕ) : Channel (d * r) d where
  rank := r
  kraus := discardKraus d r
  complete := by
    ext j k : 1
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases he : j = k
    · subst k
      rw [Matrix.one_apply_eq]
      have hentry (a : Fin r) (i : Fin d) :
          star (discardKraus d r a i j) * discardKraus d r a i j =
            if j = finProdFinEquiv (i, a) then 1 else 0 := by
        unfold discardKraus
        split <;> simp
      simp_rw [hentry]
      rw [← Fintype.sum_prod_type_right' (fun (i : Fin d) (a : Fin r) =>
        if j = finProdFinEquiv (i, a) then (1 : ℂ) else 0)]
      rw [finProdFinEquiv.sum_comp (fun k : Fin (d * r) => if j = k then (1 : ℂ) else 0)]
      simp
    · rw [Matrix.one_apply_ne he]
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro i _
      by_cases hj : j = finProdFinEquiv (i, a)
      · have hk : k ≠ finProdFinEquiv (i, a) := fun hk => he (hj.trans hk.symm)
        simp [discardKraus, hk]
      · simp [discardKraus, hj]

/-- The discarding channel sums equal second-register slices of its input. -/
theorem discard_apply_entry {d r : ℕ} (ρ : Operator (d * r)) (i j : Fin d) :
    (discard d r).apply ρ i j = ∑ a : Fin r, ρ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, a)) := by
  simp only [Channel.apply, discard, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hrow (x : Fin d) (y : Fin (d * r)) :
      (discardKraus d r a * ρ) x y = ρ (finProdFinEquiv (x, a)) y := by
    simp [Matrix.mul_apply, discardKraus, ite_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hrow]
  simp [discardKraus, mul_ite]

/-- Construct a verifier compilation once one common postprocessing channel
relates the graph and source views on both real and simulated branches. -/
def verifierCompilation {R K} (D : WitnessPreservingReduction K R)
    (P : BitProtocol) (W : RelationViewModel) (V : ViewModel)
    (toGraph : W.Verifier → V.Verifier) (fromGraph : W.Verifier → V.Simulator → W.Simulator)
    (liftInput : (A : W.Verifier) → (n : ℕ) → TrueSample R → TrueInput)
    (publicGraph : ∀ A n X, (⟨(liftInput A n X).vertices, (liftInput A n X).graph⟩ : GraphInstance) =
      D.target n X.statement)
    (postprocess : ∀ A S n X, Channel (V.views P (toGraph A) S n (liftInput A n X)).dim
      (W.views P A (fromGraph A S) n X).dim)
    (states : ∀ A S n X b, (W.views P A (fromGraph A S) n X).state b =
      (postprocess A S n X).apply ((V.views P (toGraph A) S n (liftInput A n X)).state b)) :
    VerifierCompilation D P W V where
  toGraph := toGraph
  fromGraph := fromGraph
  liftInput := liftInput
  publicGraph := publicGraph
  interpret A S n X := (postprocess A S n X).testsThrough (states A S n X)

end
end OwfCommit.OutputChannel
