import OwfCommit.Recording.GuessCircuit.Query
import OwfCommit.Recording.ParentCircuit.Family
import OwfCommit.Arguments.Initialization.Access
import OwfCommit.Recording.Controller.Data

/-!
# Circuits for recording at a source

The controller combines the guessing test with a trial that coherently records its outcome.
The request length bounds allow uniform generation of the circuits for the test and the
trial, including the fingerprint computation.
-/
namespace OwfCommit.RecorderControllerData

open ClassicalInteraction Matrix
open PublicHashKey (Index)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter width)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain source precision memory embedding)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff normal)
open RecorderControllerRequest (Query Slot Packed LocalInput)
open RecorderControllerDomain (copies Bounds)
open RecorderControllerProgram (Generates Allocation)
open RecorderControllerGuard (Cells Short Laws ShortUniform)
open RecorderControllerSetup (installed)
open TargetReductionSourceKit (Board Enquiry Verifies)
open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open AdaptiveTrial (Tagged)
open TrialSubspace.Bank (Factors)
open TerminalLiftSource (bank)
open HeavySourceEstimate.Native (sourceGuessEffect)
open RecorderControllerNative (trial)
open ResponseSamplerLabel (code read)
open FiniteGateSet (basis)
open UniformEstimateCutoff (pairs)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N) (L : Domain I N → ℕ)

local notation "M₀" => Domain I N
local notation "G₀" => source I f a large
local notation "b₀" => precision (d := d) I q a


local notation "Y₀" => pre I f L
local notation "Z₀" => act I f q a large L
local notation "D₀" => devices I f q a large L
local notation "s₀" => seed I q a d
local notation "m₀" => m I f q a large
local notation "w₀" => padded I f q a large
local notation "p₀" => (fun x => width a.sender (size x))


open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open LengthNormalization (Secure)
open TargetReductionCalibration (input)
open RecorderControllerRequest (slot pack)
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)

theorem build {Z : M₀ → ℕ} (hf : Secure f) (C : Code I) (W : WidthCode d)
    (cap : Bounds I f a large L Z) : Nonempty (Bundle I f q a large L) := by
  obtain ⟨H,V⟩ := input I N C
  have nrm := fun x : M₀ => normal I f _ (large.trans x.property)
  have sizes := TargetReductionInputs.data I f q a C W H V
  have clocks := TargetReductionWidthsPublic.widths I f q a C W H V
  have rooms := TargetReductionCalibration.data I f q a N large C W (number H 0) (number H 0)
  have base := ProverInitializationAccess.memoryWidth a.sender H V
  have E : Num size message (TargetReductionSourceKit.Clock ∘ m₀) :=
    plus H (times H (number H 2) (plus H clocks.pairs (number H 1))) (number H 1)
  obtain ⟨v,P⟩ := pack H V cap.cap sizes.copies
  obtain ⟨w,T⟩ := slot V E P rooms.padded rooms.seeds
  obtain ⟨A,issued,eq⟩ := GuessCircuitQuery.source I f q a hf C W nrm H V V P.code
  have U := T.branch.base
  have tiny (z : Z₀) := (cap.enough z.q).trans (cap.small z.q.x)
  have seeds : WordAlgorithmCalc.Computes (RecorderControllerRequest.ticks size) w
      (fun z : Z₀ => List.ofFn ((basis _).symm (useSeed I f q a large L z))) := by
    simpa only [useSeed,Equiv.symm_apply_apply] using T.tape
  obtain ⟨B,gates,body⟩ := ParentCircuitFamily.label
    (i := fun z : Z₀ => z.q.i) (t := fun z : Z₀ => z.q.t.val) (c := fun z : Z₀ => z.q.h.val)
    (z := fun z : Z₀ => z.index) (seed := useSeed I f q a large L)
    I f q a (fun z : Z₀ => size z.q.x) (fun z => nrm z.q.x)
    hf C W U.fit (U.get V) (U.get V) T.branch.site T.branch.history T.branch.ctrl tiny T.site seeds
  obtain ⟨V₀,gen,ver⟩ := TargetReductionSourceKit.generate P T A B H V
    clocks.precision clocks.pairs base sizes.label issued gates
  exact ⟨⟨⟨A,B,V₀⟩,v,w,P,T,gen,⟨eq,body,ver⟩⟩⟩

end
end OwfCommit.RecorderControllerData
