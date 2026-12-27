import OwfCommit.Recording.Roots.RootRepairGate
import OwfCommit.Recording.Roots.RootTerminalEstimate
import OwfCommit.Recording.Roots.FreshRootSetup

/-! Both root instruments use the cutoff of the installed source recorder.
The choice is determined by public lengths, before the first estimate. -/
namespace OwfCommit.RootScheduledSetup

open ClassicalInteraction NativeSenderOpening ProverInstruments PublicHashKey FreshRootSetup
open scoped Classical
noncomputable section

open private OwfCommit.FreshRootSetup.native OwfCommit.FreshRootSetup.slots from OwfCommit.Recording.Roots.FreshRootSetup
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (k : ℕ)

/-- Sender, reflection and reference data for the physical root.
The estimation and repair instruments are chosen by the schedule. -/
structure Parameters where
  circuit : Circuit
  reflects : InstrumentReflection.Implementation circuit
  rootRef : ℕ
  rootReference : Fin rootRef
  blank : Fin (CommonPhysicalRoot.Bank (OwfCommit.FreshRootSetup.native I f n h sign circuit reflects) none
    (OwfCommit.FreshRootSetup.slots I f n k) rootRef)
  sourceRef : ℕ
  sourceReference : Fin sourceRef

variable {I f n h sign k} (G : Parameters I f n h sign k)
abbrev Parameters.precision (_ : Parameters I f n h sign k) (b : ℕ) :=
  FiniteGateCompiler.precision I f n k b

abbrev Parameters.raw (b : ℕ) := HeavyInstalledEstimate.rawValue (UniformEstimateCutoff.pairs (G.precision b))

abbrev Parameters.estimate (b : ℕ) (mode : CommonRootReadout.Mode I f G.circuit n) (_ : Unit) :=
  RootTerminalEstimate.estimateAt I f G.circuit n h sign (G.precision b) mode

abbrev Parameters.trial (mode : CommonRootReadout.Mode I f G.circuit n) :=
  HeavyCommonWorkspace.atPrefix (OwfCommit.FreshRootSetup.native I f n h sign G.circuit G.reflects) mode

set_option maxHeartbeats 500000 in
/-- No private root choice is needed once the public context is fixed.
Repair acts on the observed projector and the saved raw estimate. -/
def Parameters.setup (b : ℕ) : Setup I f n h sign k where
  circuit := G.circuit
  reflects := G.reflects
  Outcome := Unit
  Estimate := RootTerminalEstimate.Label (G.precision b)
  outcomeType := inferInstance
  estimateType := inferInstance
  rootRef := G.rootRef
  rootReference := G.rootReference
  coins _ := PMF.pure ()
  estimate := G.estimate b
  repair mode := RootRepairGate.callback (G.trial mode) (OwfCommit.FreshRootSetup.slots I f n k)
    G.rootRef (G.estimate b mode) (G.raw b) (PublicRepairSchedule.η (G.precision b)/2)
    (G.precision b) G.rootReference
  blank := G.blank
  sourceRef := G.sourceRef
  sourceReference := G.sourceReference

theorem Parameters.cutoff (b : ℕ) :
    PublicRepairSchedule.nativeCutoff ((G.setup b).input b).native.recorder k = G.precision b :=
  (G.setup b).sender.precision_eq I f h sign k b

theorem Parameters.positive (b : ℕ) : 0 < G.precision b :=
  (G.cutoff b) ▸ UniformEstimateCutoff.native_positive ((G.setup b).input b).native.recorder k

end
end OwfCommit.RootScheduledSetup
