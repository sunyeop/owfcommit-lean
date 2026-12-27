import OwfCommit.Circuits.Gates.FiniteGateCompiler
import OwfCommit.Recording.Roots.FreshRootReadout
import OwfCommit.Recording.Roots.FreshRootEntrance

/-! Install the root factory with a fresh private bank at every root
entrance. The public commitment uses the stopped word law and the
entrance score proved for these operations. -/
namespace OwfCommit.FreshRootSetup

open ClassicalInteraction NativeSenderOpening PublicHashKey ProverInstruments HeavyWorkspaceSender
open SourceRootReadout Filter
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.PublicModel.positive OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev grid := ProtocolGrid.schedule I.wire f
private abbrev slots (n k : ℕ) := OwfCommit.HeavyPublicRecorder.trialPred I f n k + 1

variable (n : ℕ) (h : (grid I f).normal n = true) (sign : Bool) (k : ℕ)
private abbrev native (C : Circuit) (L : InstrumentReflection.Implementation C) :=
  CommonPhysicalRoot.nativeFamily I f C n h L sign (OwfCommit.PublicModel.positive I f h)

/-- The small sender and its root instruments. The root uses exactly the
number of slots required by a single public stop range. -/
structure Setup where
  circuit : Circuit
  reflects : InstrumentReflection.Implementation circuit
  Outcome : Type
  Estimate : Type
  outcomeType : Fintype Outcome
  estimateType : Fintype Estimate
  rootRef : ℕ
  rootReference : Fin rootRef
  coins : CommonRootReadout.Mode I f circuit n → PMF Outcome
  estimate : CommonRootReadout.Mode I f circuit n → Outcome → @Instrument Estimate estimateType circuit.memory
  repair : CommonRootReadout.Mode I f circuit n → Outcome → Estimate →
    Operator (CommonPhysicalRoot.Bank (native I f n h sign circuit reflects) none (slots I f n k) rootRef) →
      Instrument Unit (CommonPhysicalRoot.Working (native I f n h sign circuit reflects) none)
  blank : Fin (CommonPhysicalRoot.Bank (native I f n h sign circuit reflects) none (slots I f n k) rootRef)
  sourceRef : ℕ
  sourceReference : Fin sourceRef

variable {I f n h sign k} (G : Setup I f n h sign k)
instance : Fintype G.Outcome := G.outcomeType
instance : Fintype G.Estimate := G.estimateType

def Setup.prepare (mode : CommonRootReadout.Mode I f G.circuit n) : Instrument G.Outcome G.circuit.memory :=
  InstrumentComposition.sample (G.coins mode) G.circuit.memory

def Setup.sender : FiniteGateCompiler.Sender I f n where
  circuit := retainedCircuit G.circuit (HeavyCommonWorkspace.atPrefix (native I f n h sign G.circuit G.reflects) none)
    (slots I f n k) G.rootRef G.rootReference
  reflects := CommonRootReadout.reflection I f G.circuit n h G.reflects sign (slots I f n k) G.rootRef G.rootReference
  Outcome := G.Outcome
  Estimate := G.Estimate
  finiteOutcome := G.outcomeType
  finiteEstimate := G.estimateType
  factory := by
    intro i t m ctrl
    exact FreshRootReadout.factory I f G.circuit n h G.reflects sign (slots I f n k) G.rootRef G.rootReference
      G.prepare G.estimate G.repair i t m ctrl
  blank := G.blank
  ref := G.sourceRef
  reference := G.sourceReference

abbrev Setup.input (b : ℕ) := G.sender.install I f h sign k b

theorem Setup.word (b : ℕ) : (G.input b).native.ReachedRootLaw :=
  FreshRootReadout.reachedRootLaw I f G.circuit n h G.reflects sign (slots I f n k) G.rootRef G.rootReference
    G.prepare G.estimate G.repair G.blank k b _ G.sourceRef G.sourceReference
    (G.input b).native.estimate (G.input b).repair le_rfl

theorem Setup.entrance (b : ℕ) : PublicRepairSchedule.RootEntrancePreserves (G.input b).native.recorder :=
  FreshRootEntrance.entrance I f G.circuit n h G.reflects sign (slots I f n k) G.rootRef G.rootReference
    G.prepare G.estimate G.repair G.blank k b _ G.sourceRef G.sourceReference
    (G.input b).native.estimate (G.input b).repair (fun mode ρ => FreshRootEntrance.sample_preserves (G.coins mode) ρ)


end
end OwfCommit.FreshRootSetup
