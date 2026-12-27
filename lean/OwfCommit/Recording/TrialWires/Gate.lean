import OwfCommit.Recording.TrialWires.Plan
import OwfCommit.Recording.TrialWires.Swap
import OwfCommit.Recording.TrialWires.Toggle

/-! A clean-workspace test and a coherent instruction word implement
the forward and reverse gates of the local trial on the whole slot. -/
namespace OwfCommit.TrialWireGate

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open TrialWireSwap (Columns Tests conjugate)
open TrialWireToggle (clean word)
open TrialWirePlan (schedule)
open RepairOperation (Exact localDim)
open TrialDilation (forward)
open RecorderInstrument (applyGate reverseGate)
open scoped Classical

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [Fintype X] {d q k : ℕ}

def Blank (e : Fin d ↪ Fin (2^q)) (ws : List (Fin q)) : Prop :=
  ∀ x, clean ws ((basis q).symm x) = true ↔ x ∈ Set.range e

theorem tested {e : Fin d ↪ Fin (2^q)} {ws : List (Fin q)}
    (h : ws.Nodup) (he : Blank e ws) : Tests e (word ws h) := by
  intro x b i
  obtain ⟨x,rfl⟩ := (basis q).surjective x
  rw [TrialWireToggle.entry]
  have eq : clean ws x = true ↔ basis q x ∈ Set.range e := by
    simpa only [Equiv.symm_apply_apply] using he (basis q x)
  by_cases hmem : basis q x ∈ Set.range e
  · rw [ite_eq_left hmem,eq.mpr hmem]
    cases b <;> rfl
  · rw [ite_eq_right hmem,Bool.eq_false_iff.mpr (mt eq.mp hmem)]
    cases b <;> rfl

def budget (W : Word q) (ws : List (Fin q)) :=
  128 * W.length + (2 * ws.length + (ws.length + 1)^3)

def circuit (W : Word q) {ws : List (Fin q)} (h : ws.Nodup) :=
  conjugate W (word ws h)

theorem word_cost (W : Word q) {ws : List (Fin q)} (h : ws.Nodup) :
    (circuit W h).length ≤ budget W ws :=
  (TrialWireSwap.length W _).trans (Nat.add_le_add_left (TrialWireToggle.length ws h) _)

theorem reverse_cost (W : Word q) {ws : List (Fin q)} (h : ws.Nodup) :
    (backward (circuit W h)).length ≤ budget W ws := by
  simpa only [backward,List.length_map,List.length_reverse] using word_cost W h

variable {J : Instrument X d} {e : Fin d ↪ Fin (2^q)} {s : Fin (localDim J) ↪ Fin (2^(q+2))}
  {W : Word q} {ws : List (Fin q)}

theorem forward_exact (cols : Columns J e s W) (h : ws.Nodup)
    (he : Blank e ws) (hk : budget W ws ≤ k) :
    Exact s (schedule (circuit W h) ((word_cost W h).trans hk)).plan 1
      (applyGate (forward J)) :=
  TrialWirePlan.forward_exact _ s (forward J)
    (TrialWireSwap.realize J e s W cols _ (tested h he))

theorem reverse_exact (cols : Columns J e s W) (h : ws.Nodup)
    (he : Blank e ws) (hk : budget W ws ≤ k) :
    Exact s (schedule (backward (circuit W h)) ((reverse_cost W h).trans hk)).plan 1
      (reverseGate (forward J)) :=
  TrialWirePlan.reverse_exact _ s (forward J)
    (TrialWireSwap.reverse J e s W cols _ (tested h he))

end
end OwfCommit.TrialWireGate
