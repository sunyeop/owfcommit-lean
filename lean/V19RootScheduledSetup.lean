import V19RootRepairGate
import V19RootTerminalEstimate
import V19FreshRootSetup

/-! Both root instruments use the cutoff of the installed source recorder.
The choice is determined by public lengths, before the first estimate. -/
namespace OwfCommit.V19RootScheduledSetup

open ClassicalInteraction NativeSenderOpening ProverInstruments V19PublicKey V19FreshRootSetup
open scoped Classical
noncomputable section

open private OwfCommit.V19FreshRootSetup.native OwfCommit.V19FreshRootSetup.slots from V19FreshRootSetup
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (k : ℕ)

/-- Sender, reflection and reference data for the physical root.
The estimation and repair instruments are chosen by the schedule. -/
structure Parameters where
  circuit : Circuit
  reflects : V19InstrumentReflection.Implementation circuit
  rootRef : ℕ
  rootReference : Fin rootRef
  blank : Fin (V19CommonPhysicalRoot.Bank (OwfCommit.V19FreshRootSetup.native I f n h sign circuit reflects) none
    (OwfCommit.V19FreshRootSetup.slots I f n k) rootRef)
  sourceRef : ℕ
  sourceReference : Fin sourceRef

variable {I f n h sign k} (G : Parameters I f n h sign k)
abbrev Parameters.precision (_ : Parameters I f n h sign k) (b : ℕ) :=
  V19FiniteGateCompiler.precision I f n k b

abbrev Parameters.raw (b : ℕ) := V19HeavyInstalledEstimate.rawValue (V19UniformEstimateCutoff.pairs (G.precision b))

abbrev Parameters.estimate (b : ℕ) (mode : V19CommonRootReadout.Mode I f G.circuit n) (_ : Unit) :=
  V19RootTerminalEstimate.estimateAt I f G.circuit n h sign (G.precision b) mode

abbrev Parameters.trial (mode : V19CommonRootReadout.Mode I f G.circuit n) :=
  V19HeavyCommonWorkspace.atPrefix (OwfCommit.V19FreshRootSetup.native I f n h sign G.circuit G.reflects) mode

set_option maxHeartbeats 500000 in
/-- No private root choice is needed once the public context is fixed.
Repair acts on the observed projector and the saved raw estimate. -/
def Parameters.setup (b : ℕ) : Setup I f n h sign k where
  circuit := G.circuit
  reflects := G.reflects
  Outcome := Unit
  Estimate := V19RootTerminalEstimate.Label (G.precision b)
  outcomeType := inferInstance
  estimateType := inferInstance
  rootRef := G.rootRef
  rootReference := G.rootReference
  coins _ := PMF.pure ()
  estimate := G.estimate b
  repair mode := V19RootRepairGate.callback (G.trial mode) (OwfCommit.V19FreshRootSetup.slots I f n k)
    G.rootRef (G.estimate b mode) (G.raw b) (V19PublicRepairSchedule.η (G.precision b)/2)
    (G.precision b) G.rootReference
  blank := G.blank
  sourceRef := G.sourceRef
  sourceReference := G.sourceReference

theorem Parameters.cutoff (b : ℕ) :
    V19PublicRepairSchedule.nativeCutoff ((G.setup b).input b).native.recorder k = G.precision b :=
  (G.setup b).sender.precision_eq I f h sign k b

theorem Parameters.positive (b : ℕ) : 0 < G.precision b :=
  (G.cutoff b) ▸ V19UniformEstimateCutoff.native_positive ((G.setup b).input b).native.recorder k

end
end OwfCommit.V19RootScheduledSetup
