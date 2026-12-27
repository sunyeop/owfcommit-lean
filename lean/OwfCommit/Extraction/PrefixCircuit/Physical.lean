import OwfCommit.Extraction.PrefixCircuit.Basic
import OwfCommit.Extraction.PrefixCircuit.Live

/-!
# Uniform generation of the extraction prefix

The choice circuit, recording controller and honest prefix share a padded workspace. For each
selected component and repetition, the construction computes the duration and generates the
plan that saves the choice, transcript and control state.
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
open PrefixCircuit (saved)
open ResponseSamplerOption (encode)
open ChoiceCircuitCodec (save)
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

    {Y : Type} {r : Y → ℕ} {u : Y → Word}
    (p : Y → Domain I N) (c : ∀ y, Component I f (size (p y)))
    (j : ∀ y, Repetition I f (size (p y)))
    (G₀ : Access size message r u p)
    (C₀ : Num r u (fun y => (c y).val)) (J₀ : Num r u (fun y => (j y).val))

include G₀

theorem pick_serves (C : Code I) (W : WidthCode d) :
    Serves r u (fun y => pick U (p y)) (fun _ => 4) (fun _ => encode save) := by
  have D := TargetReductionCalibration.data I f q a N large C W U.left U.right
  have N₀ := G₀.get (ResponseSamplerResolve.input C N).2.1
  exact ChoiceCircuitEndpoint.serves G₀.fit (G₀.get D.memory) (G₀.get U.width)
    (G₀.get D.stops) (SourceJobEndpoint.sites C W f G₀.fit N₀) (G₀.get D.padded)
    (fun y => stop I f q a large (p y)) (fun y => slot I f q a large (p y))

include C₀ J₀

theorem duration_code : Num r u (fun y => duration U B (p y) (c y) (j y)) := by
  have H := ResponseSamplerPhysicalController.controller U B p c G₀ C₀
  exact PrefixCircuit.duration_code (I := I) (f := f)
    (n := fun y => size (p y)) (k := fun y => U.k (p y)) (h := fun y => nrm (p y))
    (sign := fun _ => a.orientation) (a := fun _ => a.bindingExponent) (b := fun y => prec (p y))
    (left := fun y => U.j (p y)) (right := fun y => U.g (p y)) (c := c) (j := j)
    P a.sender C W H C₀ J₀

theorem serves :
    Serves r u (fun y => plan U B (p y) (c y) (j y))
      (fun y => duration U B (p y) (c y) (j y)) (fun _ => encode (saved save point)) := by
  have H := ResponseSamplerPhysicalController.controller U B p c G₀ C₀
  exact PrefixCircuit.serves (I := I) (f := f)
    (n := fun y => size (p y)) (k := fun y => U.k (p y)) (h := fun y => nrm (p y))
    (sign := fun _ => a.orientation) (a := fun _ => a.bindingExponent) (b := fun y => prec (p y))
    (left := fun y => U.j (p y)) (right := fun y => U.g (p y)) (c := c) (j := j)
    (U := fun y => pick U (p y))
    P a.sender hf C W H (G₀.get U.left) (G₀.get U.right) C₀ J₀
    (pick_serves U p G₀ C W)

end
end OwfCommit.PrefixCircuitInstall
