import OwfCommit.Extraction.CHV.IdealStrategy

/-! Heisenberg effects and directed errors for finite programs whose
missing report denotes rejection. -/
namespace OwfCommit.EffectBound

open ClassicalInteraction Matrix ProverInstruments HeavyParentInstrument
open scoped Classical MatrixOrder ComplexOrder
noncomputable section

variable {X Y : Type} {d : ℕ}

def pull (S : Program X d) (E : X → Operator d) : Operator d :=
  ∑ a : S.Path, ∑ i, (S.instrument.kraus a i)ᴴ * E (S.report a) * S.instrument.kraus a i

def Near (S T : Program (Option X) d) (ε : ℝ) : Prop :=
  ∀ E : Option X → Operator d, E none = 0 → (∀ x, 0 ≤ E x) → (∀ x, E x ≤ 1) →
    pull S E - pull T E ≤ ε • (1 : Operator d)

end
end OwfCommit.EffectBound
