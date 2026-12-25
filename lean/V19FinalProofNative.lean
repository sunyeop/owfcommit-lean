import V19FinalProofTable
import V19SlotProofFinalFamily

/-! Calibration for each slot using separate coherent refinements
of the two measured instruments. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19MotionProof V19GaugeProof
open V19GaugeProof.Bank (Factors up label active slotRepair)
open V19SlotProofValid (start live size)
open V19SlotProofNested (Tag both)
open V19SlotProofLayout (Recorded wires)
open V19SlotProofCompare (cost)
open V19SlotProofFinish (CoarseBits AcceptBit block coarseExact)
open V19SlotProofReport (state)
open V19SlotProofFinalController (Pair Terminal program)
open V19RecordProofKit (Kit)
open V19GaugeProof.Emit (cellCode cellDecode cell_inverse Decoder)
open SourceStopExecution.Recorder (Record)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false


open V19AdaptiveProofTrialData (Tagged)
open V19HeavyWorkspaceSender (Layout)
open V19ResponderProofLabel (code Reading)
open V19SlotProofFinalFamily (Calibrated)
open V19CoherentProofPad (zeros)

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
  exact Carries.valid _ _ (V19ResponderProofLabel.decode n b) _ _ rfl
    _ _ _ _ (V19ResponderProofLabel.decode_code n b) carried

end
end OwfCommit.V19FinalProof
