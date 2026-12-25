import V19FinalProofAllocation
import V19FinalProofRegistered
import V19FinalProofNative
import V19MeterProofSource

/-! The calibrated terminal program on the padded sender register. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19PublicKey V19RecordProofConcrete
open V19FlowProofPlan (Plan Bounded)
open V19FlowProofSpec (record)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19SlotProofValid (start)
open V19ResponderProofLink (Final)
open V19ResponderProofData (Access Serves)
open V19RecordProofBudget (Budget)
open V19TailProofCode (Point point)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19ProtectedMiss (sitesAt)
open V19UniformSender (width)
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19PickProofCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19FiniteGateCompiler.precision
  V19PublicModelSchedule.trials V19MotionProof.ipull


open V19SourceExtraction (fingerprintBits)
open V19ProtectedMiss (indicesAt)
open V19RoutineProofMul
open V19RecordProofProgram (Devices Generates Allocation)
open V19FiniteGateSet (basis)
open V19FinishProof (checkedRead fullAnswer)
open V19ResponderProofLabel (code)
open V19HeavyFreshTrial (Opened)
open V19GaugeProof (sourceAccept Same)
open V19GaugeProof.Bank (Factors)
open V19AdaptiveProofTrialData (Tagged)
open V19HeavySourceEstimate (estimator)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : V19UniformSender.Program} {sign : Bool} {a : ℕ}
    {X : Type} {r n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))



open V19RecordProofProgram (Sized)
open V19RoutineProofSum (logTwo)
open V19MotionProof (stop_power slot_power)

variable {D} (F₀ : Factory D r u L)
  (H : Public D r u L) (S : Counts D r u)


variable {l g k : X → ℕ} (B : ∀ x, Needs F₀ x (l x) (g x) (k x))

attribute [local irreducible] V19GaugeProof.Bank.Factors
  V19HeavyFreshTrial.fresh V19CommonPhysicalRoot.masks
  V19RootRepairGate.callback V19RootTerminalEstimate.estimateAt
  V19HeavyInstalledEstimate.estimateAt V19HeavySourceEstimate.estimator
  V19UniformEstimateRepair.repair V19UniformEstimateRepair.damage
  V19HeavyWorkspaceSender.instrument V19UniformEstimateCutoff.pairs
  V19HeavySourceEstimate.Native.sourceGuessEffect

open V19RecordProofSource (estimate factors same_factors)


open V19SlotProofFinalWire (bank)
open V19RecordProofSetup (inner)
open V19MotionProof (ipull)
open V19FlowProofPlan (eval)

variable (y : Query L)
local notation "R" => D y.x
local notation "Z" => (R).G
local notation "β₀" => b y.x
local notation "i" => (R).copy
local notation "trial₀" => V19RecordProofNative.trial Z β₀ i y.val.1 y.val.2
local notation "meter₀" => ((((Z).setup β₀).input β₀).native).estimate i y.val.1 y.val.2
local notation "pad₀" => start (p := width A (n y.x)) rfl (l y.x) (g y.x)
local notation "enc₀" => inner Z (slice pad₀)
local notation "table₀" => layout F₀ B y
local notation "raw₀" => V19ResponderProofLabel.read I f (n y.x) β₀ (padded := padded D y.x)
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
    V19SlotProofFinalFamily.Calibrated (bank Z) trial₀ meter₀ (table₀).pair pad₀
      check₀ raw₀ test₀ answer₀ :=
  calibrated table₀ (bank Z) trial₀ meter₀ raw₀ check₀ answer₀ test₀
    (V19ResponderProofLabel.blank I f (n y.x) β₀)
    (fun z h => by rw [V19FinishProof.checkedRead_none]; rfl)
    (V19FinishProof.fullAnswer_none Z β₀ (R).c (R).j (R).pick (R).tape (R).target)
    (ready F₀ B y)

end
end OwfCommit.V19FinalProof
