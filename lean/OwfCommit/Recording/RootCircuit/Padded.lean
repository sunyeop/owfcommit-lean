import OwfCommit.Recording.RootCircuit.Joint
import OwfCommit.Recording.SourceCircuit.Transfer
import OwfCommit.Recording.TrialWires.Pad

/-! Uniform allocation of repair workspaces. A trial with the same
branch maps and a coherent estimate test of any smaller width suffice. -/
namespace OwfCommit.RootCircuitPadded

open ClassicalInteraction SimulatorCost MeasuredProgramPlan TrialSubspace RepairOperation
open RootCircuitFine (fine fine_pull)
open RootCircuitReorder (word)
open RootCircuitVerdict (controller)
open RootCircuitRead (RecordMatch)
open RootCircuitInstrument (repaired iff_record)
open RootCircuitSlot (good)
open SimulationBranchSpec (Realization)
open CoherentSimulationPad (port zeros)
open TrialWireNested (Tag)
open TrialWireLayout (Recorded wires)
open TrialWireFinish (CoarseBits)
open TrialWirePort (extra aligned width)
open TrialWireValid (size start)
open OpeningControlledGate (Word)
open TrialWireGate (budget)
open RootRepairGate (localRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {X A E : Type} [Fintype X] [Fintype A] [Fintype E]
  {p d k m t j n : ℕ} (c : ℕ) (dim : 2^p = d)
  (W : PhysicalWorkspace.Program (2^(p+c)))

variable (J : Instrument (Option A) d) (est : Unit → Instrument E d)
  (value : E → ℝ) (tol : ℝ) (fuel : ℕ) (y : E)

theorem repair {b : ℕ} (J' : Instrument (Option A) d) (sameJ : Same J J') (P : Plan E (2^(p+c)) k)
    (ok : Exact (port dim (zeros c)) P t (est ()))
    (R : Realization W (controller P (good value tol y)) t)
    (tag : Tag J j) (B : Word (p+j)) (recJ : Recorded J dim tag B)
    (code : Option A ↪ Bits n) (decode : Bits n → Option A) (r : Fin n ↪ Fin j)
    (inverse : ∀ z, decode (code z) = z) (values : CoarseBits J tag (localRead J id) code r)
    (timeJ : budget B (wires p j) ≤ m)
    (fit : c+(W.bits+2) ≤ b) (timeI : 128 * W.forward.length + (2*b+(b+1)^3) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeI : 2*(b+2) ≤ m)
    (time : TrialWireCompare.cost (n+1) ≤ m) :
    ∃ Q : Run (Option A) (TrialWireValid.size p j b) m (duration fuel),
      RecordMatch J' est value tol fuel y (start dim j b) Q := by
  obtain ⟨u,recI,hbit⟩ :=
    RootCircuitReorder.recorded c dim W P (good value tol y) (est ()) ok R
  let I := fine P (port dim (zeros c)) t (est ()) ok
  have same : Same I (est ()) := fine_pull P (port dim (zeros c)) t (est ()) ok
  let a := Fin.natAdd c (Fin.castAdd 2 ⟨0,W.positive⟩)
  let v := TrialWirePad.tag I u fit
  let U := TrialWirePad.word dim (word c W) fit
  have recU := TrialWirePad.recorded I dim u (word c W) fit recI
  have verdict := TrialWireEstimate.acceptBit J I v (good value tol y) (Fin.castLE fit a)
    (fun x i => (TrialWirePad.atWire I u fit ⟨x,i⟩ a).trans (hbit x i))
  have budgetU : budget U (wires p b) ≤ m := by
    unfold U
    rw [TrialWirePad.budget_eq,RootCircuitReorder.length]
    exact timeI
  obtain ⟨Q,hQ⟩ := RootCircuitSlot.compile J I est value tol fuel y dim tag v
    code decode r (Fin.castLE fit a) B U same recJ recU inverse values verdict
    timeJ budgetU freeJ freeI time
  exact ⟨Q,SourceCircuit.transfer sameJ hQ⟩

end
end OwfCommit.RootCircuitPadded
