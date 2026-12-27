import OwfCommit.Arguments.OpeningDevices.Allocation
import OwfCommit.Arguments.OpeningDevices.Registered
import OwfCommit.Arguments.OpeningDevices.Native
import OwfCommit.Recording.SourceMeter.Source

/-! The calibrated terminal program on the padded sender register. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction PublicHashKey RecorderControllerConcrete
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open TrialWireValid (start)
open ResponseSamplerLink (Final)
open ResponseSamplerData (Access Serves)
open RecorderControllerBudget (Budget)
open HonestSuffixCode (Point point)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open ProtectedMiss (sitesAt)
open SenderMachine (width)
open OperationalPooledCHV NativeIHSource InteractiveHashing
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmHistory (History)
open ChoiceCircuitCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  PublicModelSchedule.trials RepairOperation.ipull


open TreeSourceExtraction (fingerprintBits)
open ProtectedMiss (indicesAt)
open WordAlgorithmMul
open RecorderControllerProgram (Devices Generates Allocation)
open FiniteGateSet (basis)
open CandidateCheck (checkedRead fullAnswer)
open ResponseSamplerLabel (code)
open HeavyFreshTrial (Opened)
open TrialSubspace (sourceAccept Same)
open TrialSubspace.Bank (Factors)
open AdaptiveTrialData (Tagged)
open HeavySourceEstimate (estimator)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : SenderMachine.Program} {sign : Bool} {a : ℕ}
    {X : Type} {r n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))



open RecorderControllerProgram (Sized)
open WordAlgorithmSum (logTwo)
open RepairOperation (stop_power slot_power)

variable {D} (F₀ : Factory D r u L)
  (H : Public D r u L) (S : Counts D r u)


variable {l g k : X → ℕ} (B : ∀ x, Needs F₀ x (l x) (g x) (k x))

attribute [local irreducible] TrialSubspace.Bank.Factors
  HeavyFreshTrial.fresh CommonPhysicalRoot.masks
  RootRepairGate.callback RootTerminalEstimate.estimateAt
  HeavyInstalledEstimate.estimateAt HeavySourceEstimate.estimator
  UniformEstimateRepair.repair UniformEstimateRepair.damage
  HeavyWorkspaceSender.instrument UniformEstimateCutoff.pairs
  HeavySourceEstimate.Native.sourceGuessEffect

open RecorderControllerSource (estimate factors same_factors)


open TrialWireFinalWire (bank)
open RecorderControllerSetup (inner)
open RepairOperation (ipull)
open MeasuredProgramPlan (eval)

variable (y : Query L)
local notation "R" => D y.x
local notation "Z" => (R).G
local notation "β₀" => b y.x
local notation "i" => (R).copy
local notation "trial₀" => RecorderControllerNative.trial Z β₀ i y.val.1 y.val.2
local notation "meter₀" => ((((Z).setup β₀).input β₀).native).estimate i y.val.1 y.val.2
local notation "pad₀" => start (p := width A (n y.x)) rfl (l y.x) (g y.x)
local notation "enc₀" => inner Z (slice pad₀)
local notation "table₀" => layout F₀ B y
local notation "raw₀" => ResponseSamplerLabel.read I f (n y.x) β₀ (padded := padded D y.x)
local notation "check₀" => checkedRead Z β₀ (R).c (R).j (R).pick (R).tape
local notation "answer₀" => fullAnswer Z β₀ (R).c (R).j (R).pick (R).tape (R).target
local notation "test₀" => sourceAccept (R).pairs (R).fuel

theorem exact_meter :
    ∀ C, enc₀ (eval (table₀).build.estimate (table₀).build.estimateTime [] C) =
      ipull meter₀ (fun z => enc₀ (C z)) :=
  estimate Z β₀ pad₀ i y.val.1 y.val.2 (F₀.devices.guess y).dilation (F₀.correct.guess y)
    (((allocated F₀ B).space y).run (R).pairs)
    (((allocated F₀ B).space y).correct (R).pairs)

theorem ready :
    Ready table₀ (bank Z) trial₀ meter₀ raw₀ check₀ answer₀ test₀ := by
  intro a idx s
  let z := (⟨y,a,idx,s⟩ : Slots D L)
  obtain ⟨J,T,tagJ⟩ := F₀.correct.trial z
  obtain ⟨E,same,tagE⟩ := F₀.correct.test z
  have good := factors Z β₀ i y.val.1 y.val.2 (F₀.devices.guess y).dilation (F₀.correct.guess y)
  exact ⟨J,E,T,same_factors good same,tagJ,tagE⟩

theorem slots :
    TrialWireFinalFamily.Calibrated (bank Z) trial₀ meter₀ (table₀).pair pad₀
      check₀ raw₀ test₀ answer₀ :=
  calibrated table₀ (bank Z) trial₀ meter₀ raw₀ check₀ answer₀ test₀
    (ResponseSamplerLabel.blank I f (n y.x) β₀)
    (fun z h => by rw [CandidateCheck.checkedRead_none]; rfl)
    (CandidateCheck.fullAnswer_none Z β₀ (R).c (R).j (R).pick (R).tape (R).target)
    (ready F₀ B y)

end
end OwfCommit.OpeningDevice
