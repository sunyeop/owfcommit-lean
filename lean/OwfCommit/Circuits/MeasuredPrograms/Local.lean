import OwfCommit.Circuits.MeasuredPrograms.Plan
import OwfCommit.Circuits.EffectBounds.Basic

/-! Realize a measured block from its initialized columns. Only accepted, nonzero columns require labels. -/
namespace OwfCommit.MeasuredProgramLocal

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical
open MeasuredProgramPlan
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α Ω : Type} {d : ℕ} (k : ℕ) (W : SharedOpening.Word d d)
    (post : Bits W.env → α)

def action : Plan α d k where
  word _ := some W
  output h := post (pad W.env (h.headD (fun _ => false)))

theorem bounded (blank : ∀ i, W.blank i = finProdFinEquiv (i,0)) (size : W.env ≤ k)
    (time : W.gates.length ≤ k) : Bounded (action k W post) 1 := by
  intro h _ V eq
  have : W = V := Option.some.inj eq
  exact this ▸ ⟨blank,size,time⟩

abbrev block (b : Bits W.env) := slice W (basis _ b)

theorem apply (size : W.env ≤ k) (E : α → Operator d) :
    eval (action k W post) 1 [] E =
      ∑ b : Bits W.env, (block W b)ᴴ * E (post b) * block W b := by
  rw [eval]
  change (∑ i : Fin (2^W.env), (slice W i)ᴴ *
    E (post (pad W.env (pad k ((basis W.env).symm i)))) * slice W i) = _
  simp only [RoundSchedulePlan.pad_read size]
  rw [← Equiv.sum_comp (basis W.env)]
  simp only [Equiv.symm_apply_apply,block]

section
variable [Fintype Ω] (e : Ω ↪ Bits W.env) (post : Bits W.env → Option α) (S : Ω → Operator d)
    (columns : ∀ i, block W (e i) = S i)
    (support : ∀ b, post b ≠ none → block W b ≠ 0 → b ∈ Set.range e)

include columns support in
theorem accepted (size : W.env ≤ k) (E : Option α → Operator d) (zero : E none = 0) :
    eval (action k W post) 1 [] E = ∑ i, (S i)ᴴ * E (post (e i)) * S i := by
  rw [apply k W post size,← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)),Finset.sum_map]
  · simp only [columns]
  · intro b _ h
    by_cases off : post b = none
    · rw [off,zero,Matrix.mul_zero,Matrix.zero_mul]
    by_cases null : block W b = 0
    · rw [null,Matrix.mul_zero]
    obtain ⟨i,rfl⟩ := support b off null
    exact (h (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)).elim

include columns support in
theorem realize (size : W.env ≤ k) (P : HeavyParentInstrument.Program (Option α) d)
    (law : ∀ E : Option α → Operator d, E none = 0 →
      EffectBound.pull P E = ∑ i, (S i)ᴴ * E (post (e i)) * S i)
    (E : Option α → Operator d) (zero : E none = 0) :
    eval (action k W post) 1 [] E = EffectBound.pull P E :=
  (accepted k W e post S columns support size E zero).trans (law E zero).symm

end

end

end OwfCommit.MeasuredProgramLocal
