import OwfCommit.Recording.HeavySources.BasisLaw
import Mathlib.Data.Fintype.Option

/-! A finite set of public prefixes and sender controls can share one
workspace layout, even when their continuation instruments have different
Kraus ranks. Padding uses only zero branches. -/
namespace OwfCommit.HeavyCommonWorkspace

open ClassicalInteraction ProverInstruments SourceStopExecution Matrix
open scoped Classical ENNReal
noncomputable section

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (width : X → ℕ)
  (fits : ∀ x, J.rank x ≤ width x)

private def coords (x : X) : (Fin (J.rank x) ⊕ Fin (width x - J.rank x)) ≃ Fin (width x) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (fits x)))

private def extra (x : X) (k : Fin (width x)) : Operator d :=
  Sum.elim (J.kraus x) (fun _ => 0) ((coords J width fits x).symm k)

private theorem sum_extra {B : Type} [AddCommMonoid B] (x : X) (g : Operator d → B)
    (zero : g 0 = 0) : ∑ k, g (extra J width fits x k) = ∑ k, g (J.kraus x k) := by
  rw [← (coords J width fits x).sum_comp,Fintype.sum_sum_type]
  simp [extra,zero]

def pad : Instrument X d where
  rank := width
  kraus := extra J width fits
  complete := by
    simp_rw [sum_extra J width fits _ (fun K => Kᴴ*K) (by simp)]
    exact J.complete

theorem branch (x : X) (ρ : Operator d) :
    (∑ k, (pad J width fits).kraus x k * ρ * ((pad J width fits).kraus x k)ᴴ) =
      ∑ k, J.kraus x k * ρ * (J.kraus x k)ᴴ := sum_extra J width fits x (fun K => K*ρ*Kᴴ) (by simp)

theorem law (ρ : State d) : Quantum.law (pad J width fits) ρ = Quantum.law J ρ := by
  ext x
  rw [Quantum.law_apply,Quantum.law_apply,branch]

variable {P : Type} [Fintype P] (family : P → Instrument X d)

/-- Largest rank for each public outcome across the allowed prefixes. -/
def common (x : X) := Finset.univ.sup (fun p => (family p).rank x)

theorem rank_le (p : P) (x : X) : (family p).rank x ≤ common family x :=
  Finset.le_sup (f := fun p => (family p).rank x) (Finset.mem_univ p)

def atPrefix (p : P) := pad (family p) (common family) (rank_le family p)

theorem atPrefix_law (p : P) (ρ : State d) :
    Quantum.law (atPrefix family p) ρ = Quantum.law (family p) ρ := law ..

theorem common_dimension (p : P) :
    InstrumentDilation.workspace (atPrefix family p) = 1 + ∑ x, common family x := by
  change Fintype.card (Option (Σ x, Fin (common family x))) = _
  rw [Fintype.card_option,Fintype.card_sigma]
  simp [Nat.add_comm]

/-- The same physical slot dimension and selected blank work for every
prefix. No equality between the original Kraus ranks is needed. -/
theorem common_blank (p q : P) :
    InstrumentDilation.blank (atPrefix family p) = InstrumentDilation.blank (atPrefix family q) := rfl

end
end OwfCommit.HeavyCommonWorkspace
