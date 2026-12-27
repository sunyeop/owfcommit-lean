import OwfCommit.Recording.Controller.Retain

/-! Initializing both private banks preserves the underlying sender's tests. -/
namespace OwfCommit.RecorderControllerStart

open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace
open HeavyWorkspaceSender RepairOperation MeasuredProgramPlan
open ProverInstruments NativeSenderOpening RecorderControllerRetain
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.HeavyHistoryWorkspace.initialCoord
  OwfCommit.HeavyHistoryWorkspace.initialEmbed from OwfCommit.Recording.HeavySources.HistoryWorkspace

variable {d p k t : ℕ} {X : Type} [Fintype X] (J : Instrument X d) (W r : ℕ)
    (ref : Fin r)

local notation "M" => dim J W r
local notation "V" => OwfCommit.HeavyHistoryWorkspace.initialEmbed J W r ref
local notation "addr" => OwfCommit.HeavyHistoryWorkspace.initialCoord J W r ref

theorem compress {A : Operator M} {B : Operator d} {used : ℕ}
    (h : Restricts J W r used A B) : (V)ᴴ * A * V = B := by
  let bank : Stores J W r := (fun _ => InstrumentDilation.blank J,ref)
  have hb : Fresh J W r used bank := fun _ _ => rfl
  ext i j : 1
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (addr j) (Finset.mem_univ _)]
  · rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (addr i) (Finset.mem_univ _)]
    · have test : A (addr i) (addr j) = B i j := (h bank bank hb hb i j).trans (ite_eq_left rfl)
      simp [OwfCommit.HeavyHistoryWorkspace.initialEmbed,test]
    · intro a _ ne
      simp [OwfCommit.HeavyHistoryWorkspace.initialEmbed,ne]
  · intro a _ ne
    simp [OwfCommit.HeavyHistoryWorkspace.initialEmbed,ne]

theorem init {A : Operator M} {B : Operator d} {used : ℕ}
    (h : Restricts J W r used A B) (ρ : State d) :
    (A * (show Operator M from ((retainedLayout J W r).initialized (retainedBlank J W r ref) ρ).density)).trace =
      (B * ρ.density).trace := by
  rw [retained_initialized]
  change (A * (V * ρ.density * (V)ᴴ)).trace = _
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,compress J W r ref h]

abbrev Initial {m : ℕ} (R : ResponseSamplerLink.Relation m (2^p)) (ρ : State m)
    (P : Plan Unit (2^p) k) (s : ℕ) : Prop :=
  ∀ A B, R A B → (A * ρ.density).trace.re = (eval P s [] (fun _ => B) 0 0).re

theorem starts {X' : Type} [Fintype X'] (J' : Instrument X' (dim J W r)) (W' r' : ℕ) (ref' : Fin r')
    (used : ℕ) (ρ : State d) (pack : Operator (2^p) → Operator d)
    (Q : Plan Unit (2^p) k) (h : Initial (fun A B => A = pack B) ρ Q t) :
    Initial (relation J' W' r' used (fun B => onData J W r (pack B)))
      ((retainedLayout J' W' r').initialized (retainedBlank J' W' r' ref')
        ((retainedLayout J W r).initialized (retainedBlank J W r ref) ρ)) Q t := by
  intro A B eq
  rw [init J' W' r' ref' eq,init J W r ref (restrict_data (used := 0) _)]
  exact h _ _ rfl

end
end OwfCommit.RecorderControllerStart
