import OwfCommit.Arguments.OpeningDevices.Table
import OwfCommit.Recording.TrialWires.FinalFamily

/-! Calibration for each slot using separate coherent refinements
of the two measured instruments. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction RepairOperation TrialSubspace
open TrialSubspace.Bank (Factors up label active slotRepair)
open TrialWireValid (start live size)
open TrialWireNested (Tag both)
open TrialWireLayout (Recorded wires)
open TrialWireCompare (cost)
open TrialWireFinish (CoarseBits AcceptBit block coarseExact)
open TrialWireReport (state)
open TrialWireFinalController (Pair Terminal program)
open RecorderControllerKit (Kit)
open TrialSubspace.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open AdaptiveTrialData (Tagged)
open HeavyWorkspaceSender (Layout)
open ResponseSamplerLabel (code Reading)
open TrialWireFinalFamily (Calibrated)
open CoherentSimulationPad (zeros)

variable {p j g k T m l s n b t fuel w : ℕ} {X : Type} [Fintype X]
    (U : Table p j g k T m l s n b t fuel)
    (L : Layout (2^p) w) (K : Instrument X L.dim)
    (I : Instrument (Option (Fin l)) L.dim)
    (raw pick : Fin m → Fin (2^s) → Option X → Reading n b)
    (out : Option X → Option (Bits n)) (pred : Fin l → Option (Fin l) → Bool)

def Ready : Prop :=
  ∀ y z h, ∃ J E, Factors L J K ∧ Factors L E I ∧
    Tagged (U.entry y z h).D rfl J
      (jointCode (code n b) (raw z h) (pick z h) out) ∧
    Tagged (U.entry y z h).E rfl E (fun x _ => pred y x)

theorem calibrated (blank : ∀ z h, code n b (raw z h none) = zeros _)
    (blank' : ∀ z h, code n b (pick z h none) = zeros _)
    (empty : out none = none) (H : Ready U L K I raw pick out pred) :
    Calibrated L K I U.pair (start rfl j g) pick raw pred out := by
  intro y z h
  obtain ⟨J,E,B,C,D,W⟩ := H y z h
  refine ⟨J,E,B,C,?_⟩
  have carried := (U.entry y z h).carries (code n b) (raw z h) (pick z h) out J E (pred y)
    D W (blank z h) (blank' z h) empty
  exact Carries.valid _ _ (ResponseSamplerLabel.decode n b) _ _ rfl
    _ _ _ _ (ResponseSamplerLabel.decode_code n b) carried

end
end OwfCommit.OpeningDevice
