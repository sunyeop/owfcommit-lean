import OwfCommit.Extraction.PrefixCircuit.Install

/-!
# The measured prefix before a selected copy

The prefix circuit samples the recording choices and runs the preceding copies. Given enough
workspace, it preserves the relation between the two executions for every continuation that
assigns zero to abort.
-/
namespace OwfCommit.PrefixCircuitInstall
open ClassicalInteraction
open PublicHashKey (Index)
open ResponseSamplerFlow (size message)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff normal)
open ResponseSamplerData (Access Serves)
open PooledInverterInstrument (Component Repetition)
open StackProgramCode (Word)
open PublicTheorem (protocol)
open ResponseSamplerRoutines (Domain source precision memory embedding)
open IndexedWireHash (Code)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open ResponseSamplerPlacement (Installation)
open ResponseSamplerResolve (device)
open ResponseSamplerAllowance (Enough)
open RecorderControllerNative (slice)
open ResponseSamplerMachine (machine span)
open RecorderControllerDriver (driver)
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)
open WordAlgorithmSum (logTwo)
open RecorderControllerSetup (rel)
open RecorderConstructionDraw (Mixtures Draw)
open ResponseSamplerLink (Live)
open MeasuredProgramPlan (Plan Bounded)
open HonestSuffixCode (point Point)
open CHVPrefixExecution (Pick)
open ProtectedMiss (sitesAt)
open MarkedDecomposition (componentCopies)
open SelectedSourceIH (copyStart)
open RecorderConstructionPrefix (beginRun)
open RecorderConstructionHistory (run ticks)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open scoped Classical
open private OwfCommit.CHVSourceInput.choiceFintype from OwfCommit.Extraction.CHV.SourceInput
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "P" => protocol I.wire f
local notation "G" => source I f a large
local notation "Q" => device I f q a large
local notation "prec" => precision (d := d) I q a
local notation "X" => (fun x : Domain I N => (((G x).setup (prec x)).input (prec x)).native)
local notation "nrm" => (fun x : Domain I N => normal I f (size x) (large.trans x.property))

variable {I f q a large} {hf : Secure f} {C : Code I} {W : WidthCode d}
    {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x))
    (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "i₀" => componentCopies S (size x) c j
local notation "M" => span U x
local notation "D₀" => driver (Q x) c (machine U B x).operations
local notation "e" => embedding I f a large x (U.j x) (U.g x)


local notation "pad" => slice (e)
local notation "relation" => rel (G x) (prec x) pad
local notation "clock" => copyStart I.wire f (size x) i₀

theorem mixtures (l : ℕ) : Mixtures (relation l) := by
  unfold rel
  exact RecorderConstructionSelection.preserved _ _ _ _ _

local instance : Fintype (Pick (X x)) :=
  OwfCommit.CHVSourceInput.choiceFintype _ _ _

theorem draw (cap : cost I f q a large x ≤ U.k x) :
    Draw (relation 0) (pick U x) 4 (RecorderConstructionChoice.picker (X x)) := by
  unfold RecorderConstructionChoice.picker
  have pos : Nat.clog 2 (Q x).T ≤ U.k x := by unfold cost at cap; omega
  have tape : (Q x).T * Nat.clog 2 (Q x).padded ≤ U.k x := by unfold cost at cap; omega
  exact ChoiceCircuitPlan.draw (mixtures U x 0) (stop I f q a large x)
    (slot I f q a large x) pos tape

theorem live (cap : cost I f q a large x ≤ U.k x) :
    Live (relation 0) (relation clock) id (plan U B x c j) (duration U B x c j)
      (beginRun (X x) c j) := by
  obtain ⟨label,coins,_⟩ := room U x c j cap
  let valid := RecorderControllerRestricted.ready I f (size x) (nrm x) a.orientation
    a.bindingExponent P a.sender (prec x) (U.j x) (U.g x) (B x).gates (U.machines x) c
    (U.operational x c)
  have before : Live (relation 0) (relation clock) id (run (X x) c j D₀)
      (ticks (X x) c j D₀) (RecorderConstructionChoice.prior (X x) c j) :=
    RecorderConstructionHistory.live (X x) c j D₀ valid (mixtures U x 0) coins
  exact RecorderConstructionChoice.live (X x) c j (U := pick U x)
    (B := jobs U x c j) (draw U x cap) before
    (fun p z => QueryPrefix.jobsAt a.sender I f (size x) (nrm x) a.orientation
      a.bindingExponent P (prec x) (U.k x) (U.j x) (U.g x) c j p z (B x).gates label)
    (RecorderControllerSetup.zero (G x) (prec x) pad 0)
    (RecorderControllerSetup.zero (G x) (prec x) pad clock)

end
end OwfCommit.PrefixCircuitInstall
