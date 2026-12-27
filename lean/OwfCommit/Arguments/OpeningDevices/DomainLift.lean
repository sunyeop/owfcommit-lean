import OwfCommit.Arguments.OpeningDevices.DomainApply
import OwfCommit.Arguments.OpeningDevices.DomainLimit
import OwfCommit.Arguments.OpeningDevices.Core

/-! Choose one terminal budget for all requests above the uniform length threshold. -/
namespace OwfCommit.OpeningDeviceDomainLift

open StackProgramCode (Word)
open WordAlgorithmCalc
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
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
open OpeningDeviceDomainPublic (Cases request rank base present)
open OpeningDeviceDomainAPI (change_context)
open ResponseSamplerLocal (constant bounded_constant)
open OpeningDevice (Valid)
open OpeningDeviceDomainApply (Big back org data inputs bucket)
open OpeningDevice (Tiny)
open LengthNormalization (Secure)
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

variable {z : Domain I N → ℕ}

theorem project (C : Code I) {M : ℕ} {v : Cases I f q a large → Word}
    (A : Packed size message v) (clock : Num size message (duration I f q a large))
    (H : Prepared (data I f q a large (M := M)) (org I f q a large)
      (inputs I f q a large v) (z ∘ back I f q a large)) :
    Ready I f q a large z := by
  obtain ⟨fit,n,_⟩ := ResponseSamplerResolve.input C N
  let π : Big I f q a large M → Domain I N := back I f q a large
  have U : Access size message (size ∘ π) (inputs I f q a large v) π :=
    A.base.restrict Subtype.val
  obtain ⟨P,B,applyP⟩ := H
  refine ⟨M,cover π P,cover_budget π fit n U B,?_⟩
  intro l g k L G₀ K sufficient
  obtain ⟨E,V⟩ := applyP (U.get L) (U.get G₀) (U.get K) (fun x => sufficient (π x) x rfl)
  exact ⟨_,bucket I f q a large clock A V⟩

theorem reduce (C : Code I) (W : WidthCode d) (Z : Num size message z)
    (prepare : ∀ (M : ℕ) (v : Cases I f q a large → Word),
      Public (data I f q a large (M := M)) (org I f q a large)
        (inputs I f q a large v) (z ∘ back I f q a large) →
      Tiny (data I f q a large (M := M)) (z ∘ back I f q a large) →
      Prepared (data I f q a large (M := M)) (org I f q a large)
        (inputs I f q a large v) (z ∘ back I f q a large)) :
    Ready I f q a large z := by
  obtain ⟨clock,v,A,H⟩ := OpeningDeviceDomainPublic.data I f q a large C W Z
  obtain ⟨M,small⟩ := OpeningDeviceDomainLimit.small (request I f q a large) C W H
  apply project I f q a large C (M := M) A clock
  apply prepare
  · exact OpeningDeviceDomainLimit.restrict (request I f q a large) H Subtype.val
  · exact fun x => small x.val x.property

end
end OwfCommit.OpeningDeviceDomainLift
