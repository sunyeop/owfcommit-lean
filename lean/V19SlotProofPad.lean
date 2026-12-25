import V19SlotProofBare

/-! Unify several coherent workspace widths by adjoining untouched
zero wires. Every original record bit and all gate counts are preserved. -/
namespace OwfCommit.V19SlotProofPad

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningControlledGate (Word)
open V19SlotProofNested (Tag)
open V19SlotProofLayout (Recorded wires wires_length)
open V19SlotProofBare (blocks)
open V19CoherentProofPad (widen pad_injective widened_code port slice zeros)
open V19CoherentProofColumn (column)
open V19ScheduleProofPlan (pad)
open V19DecodeProofLoad (instructions)
open V19FlowProofLocal (block)
open ProverResponseLaw (insert)
open scoped Classical

noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {p d k b : ℕ} {Y : Type} [Fintype Y]
    (E : Instrument Y d) (dim : 2^p = d) (u : Tag E k) (A : Word (p+k)) (fit : k ≤ b)

def tag (fit : k ≤ b) : Tag E b :=
  u.trans ⟨pad b,pad_injective fit⟩

def word (fit : k ≤ b) : Word (p+b) := widen dim (V19SlotProofBare.word dim A) fit

theorem atWire (z : Σ y, Fin (E.rank y)) (i : Fin k) :
    tag E u fit z (Fin.castLE fit i) = u z i := by
  change pad b (u z) (Fin.castLE fit i) = _
  rw [pad,dite_eq_left (show (Fin.castLE fit i).val < k from i.isLt)]
  exact congrArg (u z) (Fin.ext rfl)

theorem length : (word dim A fit).length = A.length := by
  have w := congrArg List.length (widened_code dim (V19SlotProofBare.word dim A) fit)
  simp only [instructions,List.length_map] at w
  have castLen {a b : ℕ} (e : a = b) (x : List (Step gates a)) :
      (e ▸ x : List (Step gates b)).length = x.length := by subst b; rfl
  exact w.trans (castLen (V19SlotProofBare.eqDim k dim) A)

theorem budget_eq : V19SlotProofGate.budget (word dim A fit) (wires p b) =
    128 * A.length + (2*b + (b+1)^3) := by
  rw [V19SlotProofGate.budget,wires_length,length]

theorem recorded (h : Recorded E dim u A) : Recorded E dim (tag E u fit) (word dim A fit) := by
  unfold Recorded
  rw [word,column dim (V19SlotProofBare.word dim A) (fun _ => rfl) fit,
    ← Equiv.sum_comp (basis k)]
  simp only [Equiv.symm_apply_apply]
  change (∑ v : Bits k, insert (port dim (pad b v)) * block (V19SlotProofBare.word dim A) v) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map u)),Finset.sum_map]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    have each : block (V19SlotProofBare.word dim A) (u ⟨y,a⟩) = E.kraus y a := by
      rw [blocks E dim u A h]
      simp only [u.injective.eq_iff,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [each]
    rfl
  · intro v _ hv
    have off (z : Σ y, Fin (E.rank y)) : v ≠ u z :=
      fun eq => hv (Finset.mem_map.mpr ⟨z,Finset.mem_univ _,eq.symm⟩)
    rw [blocks E dim u A h]
    simp [off]

end
end OwfCommit.V19SlotProofPad
