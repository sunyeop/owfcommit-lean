import OwfCommit.Recording.RootCircuit.History
import OwfCommit.Recording.TrialWires.Layout

/-! Turn the exact measured schedule into an instrument with one Kraus
index for each fine history of each output. This avoids postulating a
coherent realization of a particular choice of Kraus coordinates. -/
namespace OwfCommit.RootCircuitFine

open Matrix ClassicalInteraction SimulatorCost FiniteGateSet
open MeasuredProgramPlan RepairOperation RootCircuitHistory
open TrialWireLayout (Recorded)
open OpeningControlledGate (Word)
open CoherentSimulationPad (port zeros)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d D k : ℕ} {X : Type} [Fintype X] (P : Plan X D k) (e : Fin d ↪ Fin D)
  (t : ℕ) (I : Instrument X d) (ok : Exact e P t I)

abbrev Fiber (x : X) := { p : Fine P t // label P t p = x }
def index (x : X) := (Fintype.equivFin (Fiber P t x)).symm

theorem sum_index {M : Type} [AddCommMonoid M] (f : X → Fine P t → M) :
    (∑ x, ∑ i, f x (index P t x i).val) =
      ∑ p, f (label P t p) p := by
  rw [← Fintype.sum_fiberwise (label P t) (fun p => f (label P t p) p)]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (index P t x).sum_comp (fun p => f (label P t p.val) p.val)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(index P t x i).property]

def fine (ok : Exact e P t I) : Instrument X d where
  rank x := Fintype.card (Fiber P t x)
  kraus x i := small P e t (index P t x i).val
  complete := (sum_index P t (fun _ p => (small P e t p)ᴴ * small P e t p)).trans
    (small_complete P e t I ok)

theorem fine_pull (B : X → Operator d) :
    ipull (fine P e t I ok) B = ipull I B :=
  (sum_index P t (fun x p => (small P e t p)ᴴ * B x * small P e t p)).trans
    (small_pull P e t I ok B)

variable {r q : ℕ} (tag : Fine P t ↪ Bits q)

def code (ok : Exact e P t I) : (Σ x, Fin ((fine P e t I ok).rank x)) ↪ Bits q where
  toFun z := tag (index P t z.1 z.2).val
  inj' := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have same := tag.injective eq
    have he : x = y := (index P t x i).property.symm.trans
      ((congrArg (label P t) same).trans (index P t y j).property)
    subst y
    have h : i = j := (index P t x).injective (Subtype.ext same)
    rw [h]

theorem recorded (dim : 2^r = d) (A : Word (r+q))
    (h : run A * insert (port dim (zeros q)) =
      ∑ p, insert (port dim (tag p)) * small P e t p) :
    Recorded (fine P e t I ok) dim (code P e t I tag ok) A :=
  h.trans (sum_index P t (fun _ p => insert (port dim (tag p)) * small P e t p)).symm

end
end OwfCommit.RootCircuitFine
