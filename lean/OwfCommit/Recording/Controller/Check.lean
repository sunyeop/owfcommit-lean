import OwfCommit.Recording.Controller.Stages

/-!
# Uniform access to the recorder stages

Given the register allocation and computable widths, construct uniform access to the
estimates, conditional operations and repairs at each requested index.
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
open TargetReductionCalibration (input)
open WordAlgorithmRelease (literal)

variable {j g k : Domain I N → ℕ} (B : Bundle I f q a large L)
    (fit : Allocation B.instruments j g k) (R : ready I f q a large L j g k)

theorem uniform (C : Code I) (W : WidthCode d)
    (M : Num size message L) (J : Num size message j)
    (G : Num size message g) (K : Num size message k) :
    ShortUniform G₀ (fun _ => id) L (stages I f q a large L B fit R) size message := by
  obtain ⟨H,N₀⟩ := input I N C
  have data₀ := TargetReductionCalibration.data I f q a N large C W J G
  have count := TargetReductionWidthsPublic.widths I f q a C W H N₀
  have estimate := RecorderControllerProgram.serves B.generated fit J G K count.pairs
  have operation := TargetReductionSourceKit.serves fit B.generated J G K count.precision
  refine ⟨M,literal H [],data₀.memory,K,data₀.stops,data₀.padded,data₀.seeds,
    data₀.estimate,data₀.repair,?_,?_,?_,?_⟩
  · intro Y r v p t u i A T U I'
    exact estimate.pull (B.packed.access (fun y => query I f L (p y) (t y) (u y) (i y))
      ⟨A,T,literal A.fit [],U,I'⟩)
  · intro Y r v p t u i x z w A T U I' X Z E
    exact operation.pull (B.active.access
      (fun y => action I f q a large L (p y) (t y) (u y) (i y) (x y) (z y) (w y))
      ⟨A,T,literal A.fit [],U,I'⟩ X Z E)
  · intro Y r v p t w u i A T M U I'
    exact R.serves p (fun y => (t y).val) (fun y => (w y).val) (fun y => (u y).val)
      i A T M U I'
  · intro Y r v p t w u i x A T M U I' X
    exact R.repairs p (fun y => (t y).val) (fun y => (w y).val) (fun y => (u y).val)
      i x A T M U I' X

end
end OwfCommit.RecorderControllerData
