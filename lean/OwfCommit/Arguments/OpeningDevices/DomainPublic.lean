import OwfCommit.Arguments.OpeningDevices.DomainAPI
import OwfCommit.Arguments.OpeningDevices.DomainPack
import OwfCommit.Arguments.OpeningDevices.DomainTape
import OwfCommit.Arguments.OpeningDevices.Table
import OwfCommit.Arguments.OpeningDevices.Numbers
import OwfCommit.Recording.ResponseSampler.Resolve
import OwfCommit.Hashing.TargetReduction.Select

/-! Compute every public task input and its duration on the expanded domain. -/
namespace OwfCommit.OpeningDeviceDomainPublic

open StackProgramCode (Word)
open WordAlgorithmCalc
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open TargetReductionEnvelope (extend)
open RecorderControllerBudget (Budget)
open OpeningDevice (cover cover_budget)
open ClassicalInteraction
open PublicHashKey (Index)
open SenderMachine (interpreter width)
open UniformCollisionRegistration (Request)
open TargetReductionRequest (cutoff normal)
open ResponseSamplerRoutines (Domain source precision memory embedding)
open ResponseSamplerFlow (size message)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open ResponseSamplerLink (Final)
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open MarkedDecomposition (componentCopies)
open SelectedSourceIH (copyStart)
open OpeningDevice (Task)
open HonestSuffixCode (Point point)
open HonestSuffixTape (pack)
open ChoiceCircuitCodec (save)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open ProtectedMiss (sitesAt)
open CandidateCheck (endpoint)
open NativeIHSource (Choice)
open InteractiveHashing (PublicTranscript)
open OpeningDeviceDomainAPI (Bucket Component Repetition Target Pick Tape duration Plans Ready task)
open OpeningDeviceDomainPack (Input root Packed bundle)
open OpeningDevice (Public Prepared)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open TargetReductionWidthsPublic (fingerprint)
open TargetReductionSchedule (components repetitions)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) {N : ℕ} (large : cutoff I f ≤ N)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "G" => source I f a large
local notation "b" => precision (d := d) I q a
local notation "Q" => fun x => installed (G x) (b x)
abbrev Cases :=
  Input (fun x : Domain I N => (S).componentsPred (size x)+1)
    (fun x => (S).repetitionsPred (size x)+1)
    (fun x => pivots (size x) (d (size x))) (fun x => output (size x) 0)
    (fun x => ((Q) x).T) (fun x => sitesAt I f (size x)) (fun x => ((Q) x).padded)

abbrev base (x : Cases I f q a large) : Domain I N := x.x.x

abbrev request (x : Cases I f q a large) :=
  task I f q a large x.x.x x.x.component x.x.repetition x.x.target x.pick x.tape

abbrev rank (x : Cases I f q a large) := size x.x.x

abbrev present (z : Domain I N → ℕ) (x : Cases I f q a large) := z x.x.x

variable (C : Code I) (W : WidthCode d) {z : Domain I N → ℕ}

include C W

theorem data (Z : Num size message z) :
    Num size message (duration I f q a large) ∧
    ∃ v : Cases I f q a large → Word, Packed size message v ∧
      Public (request I f q a large) (rank I f q a large) v (present I f q a large z) := by
  obtain ⟨fit,n,_⟩ := ResponseSamplerResolve.input C N
  have R := OpeningDevice.registeredSizes I f q a (n := @size _ N)
    (h := fun x => normal I f _ (large.trans x.property)) (sign := a.orientation)
    G C W fit n
  have B : Num size message (b : Domain I N → ℕ) := (fingerprint d q a W fit n).1
  have clk : Num size message (duration I f q a large) :=
    OpeningDevice.tick_code fit R.count (plus fit
      (times fit (number fit 12) (plus fit R.pairs (number fit 1))) (number fit 7)) R.precision
  obtain ⟨v,F₀⟩ := bundle (s := fun x : Domain I N => sitesAt I f (size x)) fit n
    (components f C W fit n) (repetitions f C W fit n) R.pivots R.output R.count R.padded
  have H := F₀.base.fit
  have N' := F₀.base.get n
  refine ⟨clk,v,F₀,H,N',N',F₀.base.get B,F₀.base.get Z,F₀.component,?_,?_,F₀.pick,?_,F₀.target⟩
  · exact TargetReductionSelect.component f C W (c := fun x : Cases I f q a large => x.x.component)
      (j := fun x => x.x.repetition) H N' F₀.component F₀.repetition
  · exact ChoiceCircuitCodec.site (c := fun x : Cases I f q a large => x.pick) H F₀.pick
  · exact OpeningDeviceDomainTape.history (fun x : Cases I f q a large => x.tape) H
      (F₀.base.get R.pivots) (F₀.base.get R.output) F₀.tape

end
end OwfCommit.OpeningDeviceDomainPublic
