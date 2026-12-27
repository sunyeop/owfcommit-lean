import OwfCommit.Recording.RootCircuit.Slot

/-! A recorded, repaired coarse read is an instrument on the sender.
The active workspace is allocated and then discarded inside this
instrument, so the history-column construction applies to a full repair. -/
namespace OwfCommit.RootCircuitInstrument

open Matrix ClassicalInteraction RepairOperation TrialSubspace
open HeavySourceEstimate (surround)
open RootCircuitRead UniformEstimateRepair
open TrialDilation (forward init)
open RootRepairGate (localRead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {A E X Z : Type} [Fintype A] [Fintype E] [Fintype X] [Fintype Z] [DecidableEq Z]
  {d D k t : ℕ} (J : Instrument X d) (read : Fin (localDim J) → Z)
  (repair : Z → Instrument Unit (localDim J))

def active : Instrument Z (localDim J) where
  rank z := (repair z).rank ()
  kraus z i := (repair z).kraus () i * GroupedRepair.projector (forward J) read z
  complete := by
    refine Eq.trans ?_ (GroupedRepair.measure (forward J) read).complete
    apply Finset.sum_congr rfl
    intro z _
    have law := (repair z).complete
    rw [Fintype.sum_unique] at law
    let Q := GroupedRepair.projector (forward J) read z
    calc
      _ = Qᴴ * (∑ i, ((repair z).kraus () i)ᴴ * (repair z).kraus () i) * Q := by
        simp only [Q,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by
        simp only [law,Matrix.mul_one,GroupedRepair.measure,Fintype.sum_unique]
        rfl

def instrument : Instrument Z d :=
  surround (OutputChannel.discard d (InstrumentDilation.workspace J)) (init J) (init_iso J)
    (active J read repair)

theorem iff_exact (e : Fin d ↪ Fin D) (R : Run Z D k t) :
    RecordExact J read repair e R.plan t ↔ Exact e R.plan t (instrument J read repair) := by
  unfold Exact RecordExact instrument
  simp only [surround_pull,blank_compress]
  rfl

variable (J' : Instrument (Option A) d) (est : Unit → Instrument E d)
  (value : E → ℝ) (tol : ℝ) (fuel : ℕ) (y : E)

abbrev repaired := instrument J' (localRead J' id) (repairAt J' est value tol fuel y)

theorem iff_record (e : Fin d ↪ Fin D) (R : Run (Option A) D k t) :
    RecordMatch J' est value tol fuel y e R ↔
      Exact e R.plan t (repaired J' est value tol fuel y) :=
  iff_exact J' (localRead J' id) (repairAt J' est value tol fuel y) e R

end
end OwfCommit.RootCircuitInstrument
