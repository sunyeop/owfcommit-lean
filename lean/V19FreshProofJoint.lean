import V19FreshProofBare

/-! A planned estimate and an acceptance-controlled recorded repair
fit the same sender register and pair of temporary workspaces. -/
namespace OwfCommit.V19FreshProofJoint

open ClassicalInteraction SimulatorCost V19FlowProofPlan V19GaugeProof V19MotionProof
open V19FreshProofFine (fine fine_pull)
open V19FreshProofReorder (word)
open V19FreshProofVerdict (controller)
open V19FreshProofRead (RecordMatch)
open V19FreshProofInstrument (repaired iff_record)
open V19FreshProofSlot (good)
open V19PathProofSpec (Realization)
open V19CoherentProofPad (port zeros)
open V19SlotProofNested (Tag)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofFinish (CoarseBits)
open V19SlotProofPort (extra aligned width)
open V19SlotProofValid (size start)
open V19OpeningControlledGate (Word)
open V19SlotProofGate (budget)
open V19RootRepairGate (localRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {X A E : Type} [Fintype X] [Fintype A] [Fintype E]
  {p d k m t j n : ℕ} (c : ℕ) (dim : 2^p = d)
  (W : V19PhysicalWorkspace.Program (2^(p+c)))

theorem estimate (j k : ℕ) (I : Instrument E d) (P : Run E (2^(p+extra j k)) m t)
    (ok : Exact (port dim (zeros (extra j k))) P.plan t I) :
    ∃ Q : Run E (V19SlotProofValid.size p j k) m t, Exact (start dim j k) Q.plan t I := by
  refine V19SlotProofPort.transport (width p j k).symm _ _ ?_ P I ok
  intro i
  rw [← aligned dim j k i]
  rfl

variable (J : Instrument (Option A) d) (est : Unit → Instrument E d)
  (value : E → ℝ) (tol : ℝ) (fuel : ℕ) (y : E)

theorem repair (P : Plan E (2^(p+c)) k)
    (ok : Exact (port dim (zeros c)) P t (est ()))
    (R : Realization W (controller P (good value tol y)) t)
    (tag : Tag J j) (B : Word (p+j)) (recJ : Recorded J dim tag B)
    (code : Option A ↪ Bits n) (decode : Bits n → Option A) (r : Fin n ↪ Fin j)
    (inverse : ∀ z, decode (code z) = z) (values : CoarseBits J tag (localRead J id) code r)
    (timeJ : budget B (wires p j) ≤ m)
    (timeI : budget (word c W) (wires p (c+(W.bits+2))) ≤ m)
    (freeJ : 2*(j+2) ≤ m) (freeI : 2*(c+(W.bits+2)+2) ≤ m)
    (time : V19SlotProofCompare.cost (n+1) ≤ m) :
    ∃ Q : Run (Option A) (V19SlotProofValid.size p j (c+(W.bits+2))) m (duration fuel),
      RecordMatch J est value tol fuel y (start dim j (c+(W.bits+2))) Q := by
  obtain ⟨u,recI,hbit⟩ :=
    V19FreshProofReorder.recorded c dim W P (good value tol y) (est ()) ok R
  let I := fine P (port dim (zeros c)) t (est ()) ok
  have same : Same I (est ()) := fine_pull P (port dim (zeros c)) t (est ()) ok
  let a := Fin.natAdd c (Fin.castAdd 2 ⟨0,W.positive⟩)
  have verdict := V19SlotProofEstimate.acceptBit J I u (good value tol y) a hbit
  exact V19FreshProofSlot.compile J I est value tol fuel y dim tag u
    code decode r a B (word c W) same recJ recI inverse values verdict
    timeJ timeI freeJ freeI time

end
end OwfCommit.V19FreshProofJoint
