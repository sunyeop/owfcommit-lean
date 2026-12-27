import OwfCommit.Recording.RootCircuit.Instrument
import OwfCommit.Recording.RootCircuit.Reorder
import OwfCommit.Recording.TrialWires.Estimate
import OwfCommit.Recording.TrialWires.Port
import OwfCommit.Recording.TrialWires.Bare

/-! Closing temporary quantum registers after a complete estimator or
repair. The recorded history of the measured plan is discarded only after
the physical word has restored the sender support. -/
namespace OwfCommit.RootCircuitBare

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
open TrialWirePort (extra)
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

theorem bare [Nonempty X] (P : Plan X (2^(p+c)) k) (test : X → Bool)
    (I : Instrument X d) (ok : Exact (port dim (zeros c)) P t I)
    (R : Realization W (controller P test) t) (space : c+(W.bits+2) ≤ m)
    (time : W.forward.length ≤ m) :
    ∃ Q : Run X d m 1, Exact (Function.Embedding.refl _) Q.plan 1 I := by
  obtain ⟨tag,recE,_⟩ := RootCircuitReorder.recorded c dim W P test I ok R
  let I' := fine P (port dim (zeros c)) t I ok
  have same : Same I' I := fine_pull P (port dim (zeros c)) t I ok
  obtain ⟨Q,hQ⟩ := TrialWireBare.exact I' dim tag (word c W) recE space
    ((RootCircuitReorder.length c W).le.trans time)
  exact ⟨Q,same.exact hQ⟩

variable (J : Instrument (Option A) d) (est : Unit → Instrument E d)
  (value : E → ℝ) (tol : ℝ) (fuel : ℕ) (y : E)

theorem bare_record (P : Run (Option A) (2^(p+c)) k t)
    (ok : RecordMatch J est value tol fuel y (port dim (zeros c)) P)
    (R : Realization W (controller P.plan (fun _ => false)) t)
    (space : c+(W.bits+2) ≤ m) (time : W.forward.length ≤ m) :
    ∃ Q : Run (Option A) d m 1, RecordMatch J est value tol fuel y
      (Function.Embedding.refl _) Q := by
  obtain ⟨Q,hQ⟩ := bare c dim W P.plan (fun _ => false) (repaired J est value tol fuel y)
    ((iff_record J est value tol fuel y _ P).mp ok) R space time
  exact ⟨Q,(iff_record J est value tol fuel y _ Q).mpr hQ⟩

theorem slot (P : Plan E (2^(p+c)) k)
    (ok : Exact (port dim (zeros c)) P t (est ()))
    (R : Realization W (controller P (good value tol y)) t)
    (tag : Tag J j) (B : Word (p+j)) (recJ : Recorded J dim tag B)
    (code : Option A ↪ Bits n) (decode : Bits n → Option A) (r : Fin n ↪ Fin j)
    (inverse : ∀ z, decode (code z) = z) (values : CoarseBits J tag (localRead J id) code r)
    (timeJ : budget B (wires p j) ≤ m)
    (timeI : budget (word c W) (wires p (c+(W.bits+2))) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeI : 2*(c+(W.bits+2)+2) ≤ m)
    (time : TrialWireCompare.cost (n+1) ≤ m) :
    ∃ Q : Run (Option A) (2^(p+extra j (c+(W.bits+2)))) m (duration fuel),
      RecordMatch J est value tol fuel y (port dim (zeros (extra j (c+(W.bits+2))))) Q := by
  obtain ⟨u,recI,hbit⟩ :=
    RootCircuitReorder.recorded c dim W P (good value tol y) (est ()) ok R
  let I := fine P (port dim (zeros c)) t (est ()) ok
  have same : Same I (est ()) := fine_pull P (port dim (zeros c)) t (est ()) ok
  let a := Fin.natAdd c (Fin.castAdd 2 ⟨0,W.positive⟩)
  have verdict := TrialWireEstimate.acceptBit J I u (good value tol y) a hbit
  obtain ⟨L,hL⟩ := RootCircuitSlot.compile J I est value tol fuel y dim tag u
    code decode r a B (word c W) same recJ recI inverse values verdict
    timeJ timeI freeJ freeI time
  obtain ⟨Q,hQ⟩ := TrialWirePort.align dim j (c+(W.bits+2)) L
    (repaired J est value tol fuel y) ((iff_record J est value tol fuel y _ L).mp hL)
  exact ⟨Q,(iff_record J est value tol fuel y _ Q).mpr hQ⟩

end
end OwfCommit.RootCircuitBare
