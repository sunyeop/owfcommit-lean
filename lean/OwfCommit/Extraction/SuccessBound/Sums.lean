import OwfCommit.Extraction.SuccessBound.Mass
import OwfCommit.Extraction.SuccessBound.Paths

/-! Partitioning public paths by either of the two reconstructed labels.
Restricting to a fixed target eliminates exactly one response bit per row. -/
namespace OwfCommit.ExtractionBoundSums

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundPaths ExtractionBoundMass CHVPublicHonest CHVIdealStrategy
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {r k d : ℕ}

abbrev Family (r k : ℕ) (A : Type) := PublicTranscript r k → Bits k → Bits k → A

def total (f : Family r k ℝ) : ℝ := ∑ τ, ∑ u, ∑ v, f τ u v

def restrict (s : Bits k → Bits k → Bits k) (x : Bits (k+r)) (f : Family r k ℝ) : ℝ :=
  total fun τ u v => if lookup τ (s u v) = x then f τ u v else 0

def first (u _ : Bits k) := u
def second (_ v : Bits k) := v

theorem total_congr {f g : Family r k ℝ} (h : ∀ τ u v, f τ u v = g τ u v) :
    total f = total g := congrArg total (funext fun τ => funext fun u => funext fun v => h τ u v)

theorem restrict_congr (s : Bits k → Bits k → Bits k) (x : Bits (k+r)) {f g : Family r k ℝ}
    (h : ∀ τ u v, lookup τ (s u v) = x → f τ u v = g τ u v) :
    restrict s x f = restrict s x g := by
  apply total_congr
  intro τ u v
  split
  · exact h τ u v ‹_›
  · rfl

theorem total_by (s : Bits k → Bits k → Bits k) (f : Family r k ℝ) :
    total f = ∑ x, restrict s x f := by
  have tag (τ : PublicTranscript r k) (u v : Bits k) :
      f τ u v = ∑ x : Bits (k+r), if lookup τ (s u v) = x then f τ u v else 0 := by simp
  unfold restrict total
  conv_lhs =>
    enter [2, τ, 2, u, 2, v]
    rw [tag]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]

theorem total_step (f : Family (r+1) k ℝ) :
    total f = ∑ h, ∑ b, total (fun τ u v => f (extend h b τ) u v) := by
  exact sum_extend _

theorem restrict_step (s : Bits k → Bits k → Bits k) (x : Bits (k+(r+1)))
    (f : Family (r+1) k ℝ) :
    restrict s x f = ∑ h, restrict s (Fin.tail x) (fun τ u v => f (extend h (want x h) τ) u v) := by
  unfold restrict
  rw [total_step]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (want x h)]
  · apply total_congr
    intro τ u v
    simp only [lookup_extend,true_and]
  · intro b _ hb
    simp only [total, lookup_extend, hb, false_and, ↓reduceIte, Finset.sum_const_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

theorem restrict_start (x : Bits (k+0)) (f : Family 0 k ℝ) :
    restrict second x f = ∑ u, f () u x := by
  unfold restrict total
  rw [sum_start]
  apply Finset.sum_congr rfl
  intro u _
  change (∑ v : Bits k, if v = x then f () u v else 0) = _
  simp

theorem tag_unique (τ : PublicTranscript r k) (x : Bits (k+r)) {a : ℝ} (ha : 0 ≤ a) :
    (∑ u, if lookup τ u = x then a else 0) ≤ a := by
  by_cases h : ∃ u, lookup τ u = x
  · obtain ⟨u,rfl⟩ := h
    simp only [(lookup_injective τ).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
  · push Not at h
    simpa only [h,↓reduceIte,Finset.sum_const_zero] using ha

end
end OwfCommit.ExtractionBoundSums
