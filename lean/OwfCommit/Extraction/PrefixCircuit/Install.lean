import OwfCommit.Extraction.PrefixCircuit.Length
import OwfCommit.Recording.ResponseSampler.PhysicalController
import OwfCommit.Recording.Construction.Selection
import OwfCommit.Extraction.ChoiceCircuit.Endpoint
import OwfCommit.Hashing.TargetReduction.Calibration






/-! Install the sampler and prefix program on the same padded device
as the recorder. The four extra capacity requirements can be computed
before any register widths are selected. -/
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

def cost (x : Domain I N) :=
  ((output (size x) 0 + pivots (size x) (d (size x))) +
    (S).copies.count (size x) * (S).copies.receiverWidth (size x)) +
    (Nat.clog 2 (Q x).T + (Q x).T * Nat.clog 2 (Q x).padded)

theorem cost_code (C : Code I) (W : WidthCode d) : Num size message (cost I f q a large) := by
  obtain ⟨H,L,_⟩ := ResponseSamplerResolve.input C N
  have D := TargetReductionCalibration.data I f q a N large C W L L
  have cal := HonestImplementationPrograms.build f C W H L
  have piv := SourceTag.pivots_code H L (WordAlgorithmWidth.invoke W H L)
  exact plus H (plus H (plus H (HonestImplementationCompute.out H L (number H 0)) piv)
    (times H cal.count cal.recvWidth))
    (plus H (logTwo H D.stops) (times H D.stops (logTwo H D.padded)))

variable {I f q a large} {hf : Secure f} {C : Code I} {W : WidthCode d}
    {floor : Domain I N → ℕ} (U : Installation I f q a large floor)
    (B : ∀ x, Enough hf C W a.sender (size x) (device I f q a large x).W (U.k x))
    (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "i₀" => componentCopies S (size x) c j
local notation "M" => span U x
local notation "D₀" => driver (Q x) c (machine U B x).operations
local notation "e" => embedding I f a large x (U.j x) (U.g x)

theorem stop (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (large : cutoff I f ≤ N) (x : Domain I N) :
    2 ^ Nat.clog 2 (device I f q a large x).T = (device I f q a large x).T :=
  RepairOperation.stop_power I f (size x) a.bindingExponent

theorem slot (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (large : cutoff I f ≤ N) (x : Domain I N) :
    2 ^ Nat.clog 2 (device I f q a large x).padded = (device I f q a large x).padded :=
  RepairOperation.slot_power I f (size x)

def pick : Plan (Option (Pick (X x))) (2^M) (U.k x) :=
  ChoiceCircuitPlan.plan M (U.k x) (sitesAt I f (size x))
    (stop I f q a large x) (slot I f q a large x)

def jobs (p : Pick (X x)) (z : Point) :=
  QueryPrefix.pre a.sender I f (size x) (U.k x) (U.j x) (U.g x) i₀ p.site z

def plan := RecorderConstructionChoice.first (X x) (pick U x)
  (run (X x) c j D₀) (ticks (X x) c j D₀) (jobs U x c j)

def duration := 4 + (ticks (X x) c j D₀ + QueryPrefix.ticks I f (size x))

theorem first_length {t : ℕ} (traffic : HonestImplementationTraffic.Width
      (ExchangeGrammar.rule I.wire f) (size x) t)
    (hist : List (Bits (U.k x))) {z : Pick (X x)} {s : Point}
    (out : (plan U B x c j).output hist = some (z,s)) :
    (point s).length ≤ QueryPrefix.limit a.sender I f (size x)
      (PrefixCircuit.initialBound a.sender I f (size x) t) :=
  PrefixCircuit.first_length a.sender I f (size x) (nrm x) a.orientation
    a.bindingExponent P (prec x) (U.j x) (U.g x) (B x).gates (U.machines x)
    c j (pick U x) traffic hist out

theorem room (cap : cost I f q a large x ≤ U.k x) :
    (output (size x) 0 + pivots (size x) (d (size x)) ≤ U.k x) ∧
    (SourceCoinsEarlier.width I f (size x) i₀ ≤ U.k x) ∧
    (Nat.clog 2 (Q x).T ≤ U.k x) ∧
    ((Q x).T * Nat.clog 2 (Q x).padded ≤ U.k x) := by
  have used := Nat.mul_le_mul_right ((S).copies.receiverWidth (size x)) (i₀).isLt.le
  unfold cost at cap
  unfold SourceCoinsEarlier.width
  exact ⟨by omega,used.trans (by omega),by omega,by omega⟩

theorem bounded (cap : cost I f q a large x ≤ U.k x) :
    Bounded (plan U B x c j) (duration U B x c j) := by
  obtain ⟨label,coins,position,tape⟩ := room U x c j cap
  obtain ⟨b,H,_⟩ := (B x).final
  exact RecorderConstructionChoice.bounded (X x)
    (ChoiceCircuitPlan.bounded M _ (stop I f q a large x) (slot I f q a large x) position tape)
    (RecorderConstructionHistory.bounded (X x) c j D₀ (ResponseSamplerMachine.safe U B x c H) coins)
    (fun p s => QueryPrefix.bounded a.sender I f (size x) (U.k x) (U.j x) (U.g x)
      i₀ p.site s (B x).gates label)

end
end OwfCommit.PrefixCircuitInstall
