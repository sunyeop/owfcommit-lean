import OwfCommit.Recording.RootCircuit.Read
import OwfCommit.Recording.TrialSubspace.Transport
import OwfCommit.Recording.TrialWires.Finish

/-! An estimator with any Kraus presentation of the same instrument
may drive the physical alternating repair. This statement keeps the
original estimate and the original observation in the target branch. -/
namespace OwfCommit.RootCircuitSlot

open ClassicalInteraction RepairOperation TrialSubspace RootCircuitRead
open TrialWireBuild (joint)
open TrialWireLayout (Recorded wires)
open TrialWireValid (size start)
open TrialWireNested (Tag both)
open TrialWireFinish (CoarseBits AcceptBit)
open OpeningControlledGate (Word)
open TrialWireGate (budget)
open RootRepairGate (activeEstimate working localRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {A E : Type} [Fintype A] [Fintype E] {d D m n p j k : ℕ}
  (J : Instrument (Option A) d) (I : Instrument E d)
  (est : Unit → Instrument E d) (value : E → ℝ) (tol : ℝ) (fuel : ℕ) (y : E)

def good (x : E) : Bool := decide (|value x - value y| ≤ tol)

theorem transfer (e : Fin d ↪ Fin D) (a : Fin (localDim J) ↪ Fin D)
    (b : Fin (localDim (joint J I)) ↪ Fin D) (C : Components (Option A) D m)
    (valid : Valid J (joint J I) (localRead J id) (good value tol y) e a b C)
    (eq : Same I (est ())) :
    RecordMatch J est value tol fuel y e (recorded C fuel) :=
  recorded_congr J (joint J I) (activeEstimate J est ()) (localRead J id)
    (good value tol y) e a b C valid (eq.active (working J)) fuel

variable (dim : 2^p = d) (t : Tag J j) (u : Tag I k)
  (code : Option A ↪ Bits n) (decode : Bits n → Option A)
  (r : Fin n ↪ Fin j) (a : Fin k)
  (W : Word (p+j)) (B : Word (p+k))

theorem compile (eq : Same I (est ())) (recJ : Recorded J dim t W) (recI : Recorded I dim u B)
    (inverse : ∀ z, decode (code z) = z) (values : CoarseBits J t (localRead J id) code r)
    (verdict : AcceptBit J I u (good value tol y) a)
    (timeJ : budget W (wires p j) ≤ m) (timeI : budget B (wires p k) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeI : 2*(k+2) ≤ m) (time : TrialWireCompare.cost (n+1) ≤ m) :
    ∃ R : Run (Option A) (size p j k) m (duration fuel),
      RecordMatch J est value tol fuel y (start dim j k) R := by
  obtain ⟨C,valid⟩ := TrialWireFinish.valid J I dim t u (localRead J id) (good value tol y)
    code decode r a W B recJ recI inverse values verdict timeJ timeI freeJ freeI time
  exact ⟨recorded C fuel, transfer J I est value tol fuel y _ _ _ C valid eq⟩

end
end OwfCommit.RootCircuitSlot
