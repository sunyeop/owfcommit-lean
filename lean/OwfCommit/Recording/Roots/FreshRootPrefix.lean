import OwfCommit.Recording.Roots.FreshRootSetup
import OwfCommit.Recording.Roots.FreshRootProgram

/-! Use the actual reset-root program at each reached mask. The remaining
interfaces describe the analytic prefix losses and their scheduled rates. -/
namespace OwfCommit.FreshRootPrefix

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open FreshRootSetup PublicHashKey RetainedWorkspace HeavyWorkspaceSender
open scoped Classical
noncomputable section
set_option quotPrecheck false

open private OwfCommit.FreshRootSetup.slots OwfCommit.FreshRootSetup.native from OwfCommit.Recording.Roots.FreshRootSetup
open private OwfCommit.PublicModel.J OwfCommit.PublicModel.s OwfCommit.PublicModel.copy
  OwfCommit.PublicModel.slots from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.PublicRepairSchedule.maskLaw OwfCommit.PublicRepairSchedule.candidates
  OwfCommit.PublicRepairSchedule.root from OwfCommit.Binding.Reduction.PublicRepairSchedule
open private OwfCommit.RootRepairBound.atMask OwfCommit.RootRepairBound.oneSet from OwfCommit.Recording.Roots.RootRepairBound
open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k : ℕ}
  (G : Setup I f n h sign k)

private abbrev Component := Fin (OwfCommit.PublicModel.J I f n)
private abbrev Repetition := Fin (OwfCommit.PublicModel.s I f n)
private abbrev copyAt (c : Component (I := I) (f := f) (n := n))
    (j : Repetition (I := I) (f := f) (n := n)) := OwfCommit.PublicModel.copy (n := n) I f c j

local notation "sender" => G.sender
local notation "N₀" => (OwfCommit.FreshRootSetup.native I f n h sign G.circuit G.reflects)
local notation "slots₀" => (OwfCommit.FreshRootSetup.slots I f n k)

local instance : Fintype (sender).Outcome := (sender).finiteOutcome
local instance : Fintype (sender).Estimate := (sender).finiteEstimate

private def programDecider {C Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] {m : ℕ}
    {P : C → Plan Ω E A m} {base target : DecidableEq A}
    (R : @RecorderRepairCost.Program C Ω E A _ _ _ base m P) :
    @RecorderRepairCost.Program C Ω E A _ _ _ target m P :=
  (Subsingleton.elim base target) ▸ R

set_option maxHeartbeats 500000 in
private def innerProgram (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (t : Transcript) (mask : Message) (ctrl : G.circuit.Control) :
    RecorderRepairCost.Program (fun _ : Unit => (sender).factory i t mask ctrl) :=
  let mode := CommonPhysicalRoot.select I f G.circuit n i t mask ctrl
  programDecider (FreshRootProgram.physical (HeavyCommonWorkspace.atPrefix N₀ mode) slots₀ G.rootRef
    (G.prepare mode) (G.estimate mode) (G.repair mode) (fun _ => TrialDilation.halt false G.circuit.memory))

variable (b : ℕ)
local notation "X" => (G.input b)
local notation "Q" => (G.input b).native.recorder
local notation "anchor" => (OwfCommit.HeavyOperationalRecorder.anchor I f (X).circuit n h (X).reflects
  sign (X).factory (X).blank k)
local notation "bank" => (HeavyBankSize.capacity I f n (Q).T)
local notation "maskLaw" => (OwfCommit.PublicRepairSchedule.maskLaw (Q))
local notation "lists" => (OwfCommit.PublicRepairSchedule.candidates (Q))
local notation "rootPlan" => (OwfCommit.PublicRepairSchedule.root (Q))

private abbrev Mask := PostMaskCut.Masked (Q).circuit
  (OrderedRecorder.Memory F (ProtocolGrid.schedule I.wire f) n (Q).W
    (SourceInstrument.Saved (Q).T (Q).padded (Q).estimates
      (2^TreeSourceExtraction.fingerprintBits (d n) (Q).b) (ProtectedMiss.indicesAt n) (2^(Q).b)
      (OwfCommit.PublicModel.slots I f n)))

variable (c : Component (I := I) (f := f) (n := n)) (j : Repetition (I := I) (f := f) (n := n))
local notation "i" => (copyAt c j)

set_option maxHeartbeats 750000 in
/-- The concrete physical root wiring on this actual outer-source mask.
The guessing test here is replaced by the native score below. -/
def wiring (m : Mask G b) : RecorderRepairCost.Program (fun _ : Unit =>
    OwfCommit.RootRepairBound.atMask I f (Q).circuit n rootPlan i m) :=
  FreshRootProgram.retained anchor bank (X).ref (X).reference
    (innerProgram G i m.transcript m.packet m.control)

private abbrev measuredPrefixes (m : Mask G b) :=
  RecorderRepairCost.PrefixBounds (RootRepairBound.checkpoint m.state)
    (RootRepairBound.nativeProgram I f (Q).circuit n h rootPlan c i sign m (wiring G b c j m))
    (OwfCommit.RootRepairBound.oneSet (lists c j m)) (Q).W

local notation "N" => (PublicRepairSchedule.nativeCutoff (Q) k)

/-- The remaining root analysis bounds the actual native guessing score
at the reached prefixes of the fixed physical program. -/
structure RootAnalysis where
  prefixes : ∀ c j m, some m ∈ (maskLaw c j).support → measuredPrefixes G b c j m
  cycleRate : ∀ c j m (seen : some m ∈ (maskLaw c j).support) ω,
    (prefixes c j m seen).cycleRate () ω ≤ PublicRepairSchedule.cycle ((lists c j m).card+2) N
  terminalRate : ∀ c j m (seen : some m ∈ (maskLaw c j).support) ω,
    (prefixes c j m seen).finalRate () ω ≤ PublicRepairSchedule.terminal N

/-- Assemble the existing root repair certificate with fixed physical wiring. -/
def RootAnalysis.root (P : RootAnalysis G b) : (X).native.RootRepair :=
  fun c j m seen => ⟨wiring G b c j m,P.prefixes c j m seen⟩

/-- The reset entrance preserves the score by construction. Only the
two analytic rate bounds are read from the prefix analysis. -/
theorem RootAnalysis.rates (P : RootAnalysis G b) : (X).RootRates (G.word b) P.root where
  preserves := G.entrance b
  cycleRate := P.cycleRate
  terminalRate := P.terminalRate

end
end OwfCommit.FreshRootPrefix
