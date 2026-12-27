import OwfCommit.Strings.External.PositiveHybrid

/-!
# Controlling a single change in the opening experiment

The hybrid measures message bits in order. Within a fixed prefix and bit
value the comparison preserves coherence between different witnesses.
The destination subspace only checks the selected coordinate.
-/
namespace OwfCommit.LengthPositive

open Matrix ProverInstruments
open EdgeDephasing (selection)
open StringCommitment (Sender Row valid slot earlier outputs test arm arm_score arm_sum)
open scoped Classical ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2700

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ) (x : Row)
  (ρ : State (2^A.width n)) (i : Fin (m n))

/-- For a fixed committed state, the squared change caused by measuring
one more bit is at most twice the corresponding transition score. -/
theorem arm_square :
    ((arm P A n x i).score P n (slot P n i.val x.1) false ρ.density -
      (arm P A n x i).score P n (slot P n i.val x.1) true ρ.density)^2 ≤
      2 * positive P A n x ρ i := by
  let T := test P A n x ρ
  let D := T.data P n (m n)
  let bit := fun j => (outputs A n x j i).1
  have B : D.labels.measuredBit i = bit := (T.real_position P n (le_refl _) i).2.1
  have prefixState : ∀ a b, D.hybridState i.val a b =
      if earlier A n x i a = earlier A n x i b then selection (valid P A n x) T.state a b else 0 := by
    intro a b
    have same : earlier A n x i a = earlier A n x i b ↔ T.Agrees i.val a b :=
      ⟨fun h j hj => congrFun h ⟨j.val,hj⟩,
        fun h => funext fun j => h ⟨j.val,j.isLt.trans i.isLt⟩ j.isLt⟩
    rw [if_congr same rfl rfl]
    exact T.prefix_entry P n (le_refl _) i.val a b
  have sub : ∀ j, right (valid P A n x) bit j = true → goal P A n x i j = true := by
    intro j h
    simp only [right,Bool.and_eq_true] at h
    simp only [goal,Bool.and_eq_true]
    exact ⟨T.valid_at P n h.1 i,h.2⟩
  have small : (D.hybridState i.val).trace.re ≤ 1 := by
    rw [D.hybridState_trace]
    exact D.traceLeOne
  rw [arm_score,arm_score]
  change ((D.coherent i).signedGap P n)^2 ≤ _
  rw [D.coherentGap,EdgeDephasing.AcceptedData.hybrid,EdgeDephasing.AcceptedData.hybrid,
    D.hybridState_step i,B]
  exact hybrid_square (valid P A n x) bit (earlier A n x i) prefixState
    T.effect_pos.isHermitian.eq (D.hybridState_pos i.val) small _ sub

end
end OwfCommit.LengthPositive
