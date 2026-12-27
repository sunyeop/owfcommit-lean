import OwfCommit.Arguments.Provers.OpeningAttack

/-! Finite-support expectations of preparation matrices along a native
execution. The outcome type can include a variable-size private register. -/
namespace OwfCommit.NPPathMean
open Matrix
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} {z : ℕ}

def mean (μ : PMF X) (f : X → Operator z) : Operator z := ∑' x, (μ x).toReal • f x

theorem congr_support (μ : PMF X) (f g : X → Operator z) (eq : ∀ x ∈ μ.support, f x = g x) :
    mean μ f = mean μ g := by
  apply tsum_congr
  intro x
  by_cases h : x ∈ μ.support
  · rw [eq x h]
  · have hz : μ x = 0 := not_ne_iff.mp (fun ne => h ((PMF.mem_support_iff _ _).mpr ne))
    simp [hz]

theorem on_set (μ : PMF X) (f : X → Operator z) (s : Finset X) (inc : μ.support ⊆ ↑s) :
    mean μ f = ∑ x ∈ s, (μ x).toReal • f x := by
  apply tsum_eq_sum
  intro x missing
  have zero : μ x = 0 := not_ne_iff.mp (fun h => missing (inc ((PMF.mem_support_iff _ _).mpr h)))
  simp [zero]

theorem pure (x : X) (f : X → Operator z) : mean (PMF.pure x) f = f x := by
  rw [on_set _ _ {x} (by simp [PMF.support_pure])]
  simp

theorem bind (μ : PMF X) (ν : X → PMF Y) (f : Y → Operator z)
    (base : μ.support.Finite) (finite : ∀ x ∈ μ.support, (ν x).support.Finite) :
    mean (μ.bind ν) f = mean μ (fun x => mean (ν x) f) := by
  classical
  let s := base.toFinset
  have hs (x : X) : x ∈ s ↔ x ∈ μ.support := base.mem_toFinset
  let t := (base.biUnion finite).toFinset
  have ht (x : X) (hx : x ∈ s) : (ν x).support ⊆ ↑t := by
    intro y mem
    apply (base.biUnion finite).mem_toFinset.mpr
    exact Set.mem_iUnion₂.mpr ⟨x,(hs x).mp hx,mem⟩
  have outside (x : X) (h : x ∉ s) : μ x = 0 :=
    not_ne_iff.mp (fun ne => h ((hs x).mpr ((PMF.mem_support_iff _ _).mpr ne)))
  have atom (y : Y) : ((μ.bind ν) y).toReal = ∑ x ∈ s, (μ x).toReal * (ν x y).toReal := by
    rw [PMF.bind_apply,tsum_eq_sum (s := s) (fun x h => by rw [outside x h,zero_mul]),
      ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (μ.apply_ne_top _) ((ν x).apply_ne_top _))]
    simp only [ENNReal.toReal_mul]
  rw [on_set _ _ t (by intro y h; obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
                       exact ht x ((hs x).mpr hx) hy),on_set μ _ s (fun x hx => (hs x).mpr hx)]
  simp_rw [atom,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [on_set (ν x) f t (ht x hx),Finset.smul_sum]

theorem map (μ : PMF X) (g : X → Y) (f : Y → Operator z) (base : μ.support.Finite) :
    mean (μ.map g) f = mean μ (fun x => f (g x)) := by
  rw [← PMF.bind_pure_comp,bind μ _ _ base (fun x _ => by simp [PMF.support_pure])]
  simp only [Function.comp_apply,pure]

theorem enumerated {k : ℕ} (μ : PMF X) (idx : Fin k ≃ μ.support) (f : X → Operator z) :
    mean μ f = ∑ i, (μ (idx i).val).toReal • f (idx i).val := by
  change (∑' x, (μ x).toReal • f x) = _
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin k)),idx.tsum_eq (fun x : μ.support => (μ x.val).toReal • f x.val)]
  symm
  apply tsum_subtype_eq_of_support_subset (f := fun x : X => (μ x).toReal • f x) (s := μ.support)
  intro x hx
  apply (PMF.mem_support_iff _ _).mpr
  intro zero
  exact hx (by simp [zero])

end
end OwfCommit.NPPathMean
