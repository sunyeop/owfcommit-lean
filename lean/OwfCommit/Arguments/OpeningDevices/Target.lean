import OwfCommit.Arguments.OpeningDevices.Controller

/-! Branch selection from the full-width physical label. -/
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


open AdaptiveTrialData (Device Built Tagged)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul WordAlgorithmBit
open WordAlgorithmRelease WordAlgorithmGrowth WordAlgorithmLoop
open WordAlgorithmTable (Given)
open WordAlgorithmSum (numEq)
open GateArithmeticTable (index lift room)
open ResponseSamplerData (Access Serves)
open GateArithmeticPacket (cat)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open MeasuredProgramSpec (record)


open ResponseSamplerLabel (code Reading)
open TrialWireFinalServe (Testable)
open TrialWireFinalTarget (label)
open FiniteGateSet (basis)
open WordAlgorithmHistory (History)
open ThresholdParameters (output)
open InteractiveHashing NativeIHSource

variable {X : Type} {r n b m : X → ℕ} {u : X → Word}

private theorem shortened {n b : ℕ} (z : Reading n b) :
    (if code n b z 0 then printed n b z else [false]) =
      TrialWireFinalTarget.label (basis (output n 0)).symm
        (fun v => List.ofFn ((basis b).symm v)) z := by
  rcases z with _ | ⟨i,j⟩
  · rfl
  simp [code,printed,ResponseSamplerLabel.encode,List.ofFn_succ,
    FairTapeMachine.append_cells,TrialWireFinalTarget.label,ResponseSamplerOption.encode]

theorem criterion (t : ∀ x, PublicTranscript (m x) (output (n x) 0))
    (target : ∀ x, Bits (output (n x) 0 + m x))
    (K : Computes r u (digits fun x => output (n x) 0))
    (T : History r u (fun x => encodeFrom 0 (t x)))
    (B : Computes r u (fun x => List.ofFn (target x))) :
    Testable r u (fun x => printed (n x) (b x))
      (fun x z => decide (lookupIndex (basis (output (n x) 0)).symm (t x) z = target x)) := by
  intro Y s v a z H R
  apply TrialWireFinalTarget.testable (fun x => (basis (output (n x) 0)).symm)
    t target (fun x v => List.ofFn ((basis (b x)).symm v)) K T B a z H
  have first := readBit (v := fun y => code (n (a y)) (b (a y)) (z y)) (i := fun _ => 0)
    H.fit R (number H.fit 0)
  exact (byBit H.fit first R (literal H.fit [false])).output fun y => shortened _

end
end OwfCommit.OpeningDevice
