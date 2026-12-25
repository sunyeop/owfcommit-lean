import V19RecordProofStages

namespace OwfCommit.V19RecordProofData

open ClassicalInteraction Matrix
open V19PublicKey (Index)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter width)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain source precision memory embedding)
open V19TargetProofSchedule (Num)
open V19TargetProofRequest (cutoff normal)
open V19RecordProofRequest (Query Slot Packed LocalInput)
open V19RecordProofDomain (copies Bounds)
open V19RecordProofProgram (Generates Allocation)
open V19RecordProofGuard (Cells Short Laws ShortUniform)
open V19RecordProofSetup (installed)
open V19TargetProofSourceKit (Board Enquiry Verifies)
open V19RoutineProofTrace (record)
open V19StackProofCode (Word)
open V19AdaptiveProofTrial (Tagged)
open V19GaugeProof.Bank (Factors)
open V19EndLiftProofSource (bank)
open V19HeavySourceEstimate.Native (sourceGuessEffect)
open V19RecordProofNative (trial)
open V19ResponderProofLabel (code read)
open V19FiniteGateSet (basis)
open V19UniformEstimateCutoff (pairs)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision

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


open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19TargetProofCalibration (input)
open V19RoutineProofRelease (literal)

variable {j g k : Domain I N → ℕ} (B : Bundle I f q a large L)
    (fit : Allocation B.instruments j g k) (R : ready I f q a large L j g k)

theorem uniform (C : Code I) (W : WidthCode d)
    (M : Num size message L) (J : Num size message j)
    (G : Num size message g) (K : Num size message k) :
    ShortUniform G₀ (fun _ => id) L (stages I f q a large L B fit R) size message := by
  obtain ⟨H,N₀⟩ := input I N C
  have data₀ := V19TargetProofCalibration.data I f q a N large C W J G
  have count := V19TargetProofWidthsPublic.widths I f q a C W H N₀
  have estimate := V19RecordProofProgram.serves B.generated fit J G K count.pairs
  have operation := V19TargetProofSourceKit.serves fit B.generated J G K count.precision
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
end OwfCommit.V19RecordProofData
