import V19FinalProofController

/-! Branch selection from the full-width physical label. -/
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


open V19AdaptiveProofTrialData (Device Built Tagged)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul V19RoutineProofBit
open V19RoutineProofRelease V19RoutineProofGrowth V19RoutineProofLoop
open V19RoutineProofTable (Given)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (index lift room)
open V19ResponderProofData (Access Serves)
open V19CircuitProofPacket (cat)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep encodeStep)
open V19FlowProofSpec (record)


open V19ResponderProofLabel (code Reading)
open V19SlotProofFinalServe (Testable)
open V19SlotProofFinalTarget (label)
open V19FiniteGateSet (basis)
open V19RoutineProofHistory (History)
open V19Parameters (output)
open InteractiveHashing NativeIHSource

variable {X : Type} {r n b m : X → ℕ} {u : X → Word}

private theorem shortened {n b : ℕ} (z : Reading n b) :
    (if code n b z 0 then printed n b z else [false]) =
      V19SlotProofFinalTarget.label (basis (output n 0)).symm
        (fun v => List.ofFn ((basis b).symm v)) z := by
  rcases z with _ | ⟨i,j⟩
  · rfl
  simp [code,printed,V19ResponderProofLabel.encode,List.ofFn_succ,
    V19FairTapeMachine.append_cells,V19SlotProofFinalTarget.label,V19ResponderProofOption.encode]

theorem criterion (t : ∀ x, PublicTranscript (m x) (output (n x) 0))
    (target : ∀ x, Bits (output (n x) 0 + m x))
    (K : Computes r u (digits fun x => output (n x) 0))
    (T : History r u (fun x => encodeFrom 0 (t x)))
    (B : Computes r u (fun x => List.ofFn (target x))) :
    Testable r u (fun x => printed (n x) (b x))
      (fun x z => decide (lookupIndex (basis (output (n x) 0)).symm (t x) z = target x)) := by
  intro Y s v a z H R
  apply V19SlotProofFinalTarget.testable (fun x => (basis (output (n x) 0)).symm)
    t target (fun x v => List.ofFn ((basis (b x)).symm v)) K T B a z H
  have first := readBit (v := fun y => code (n (a y)) (b (a y)) (z y)) (i := fun _ => 0)
    H.fit R (number H.fit 0)
  exact (byBit H.fit first R (literal H.fit [false])).output fun y => shortened _

end
end OwfCommit.V19FinalProof
