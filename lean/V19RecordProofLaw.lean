import V19RecordProofStages
import V19MeterProofSource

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


open V19CommonPhysicalRoot (select masks)
open V19PreKeyExecution (boundary)
open V19HeavySourceEstimate (estimator)

attribute [local irreducible] V19UniformEstimateRepair.repair V19UniformEstimateRepair.damage
  V19HeavyWorkspaceSender.instrument V19HeavyInstalledEstimate.estimateAt
  V19HeavySourceEstimate.estimator V19UniformEstimateCutoff.pairs
  V19HeavySourceEstimate.Native.sourceGuessEffect V19MotionProof.ipull V19MotionProof.localPull
  V19GaugeProof.source

private theorem selected (x : M₀) (t : Transcript) (w u : Message) (i : Fin (copies I f x))
    (reach : (t,w,u) ∈ masks (G₀ x).circuit (V19Grid.schedule I.wire f) (size x)
      (V19Abort.rule I.wire f) (boundary (V19Grid.schedule I.wire f) (size x) i)) :
    (select I f (G₀ x).circuit (size x) i t w u).isSome = true := by
  unfold select
  rw [dite_eq_left (V19FiniteProofPadding.mem_mask (n := size x) reach)]
  rfl

private theorem short (x : M₀) (t : Short record (L x)) (w u : Short (id : Word → Word) (L x)) :
    (record t.val).length + w.val.length + u.val.length ≤ limit I L x := by
  have ht := t.property
  have hw : w.val.length ≤ L x+1 := w.property
  have hu : u.val.length ≤ L x+1 := u.property
  unfold limit
  omega

variable {j g k : Domain I N → ℕ} (B : Bundle I f q a large L)
    (fit : Allocation B.instruments j g k) (R : ready I f q a large L j g k)

theorem laws (x : M₀) :
    Laws (G₀ x) (b₀ x) (embedding I f a large x (j x) (g x)) id (L x)
      (stages I f q a large L B fit R x) where
  estimate t u i _ :=
    V19RecordProofSource.estimate (G₀ x) (b₀ x) (embedding I f a large x (j x) (g x))
      i t.val u.val (B.instruments.guess (query I f L x t u i)).dilation
      (B.correct.guess (query I f L x t u i)) _
      ((fit.space (query I f L x t u i)).correct _)
  root t w u i reached :=
    R.correct x t.val w.val u.val i (short I L x t w u)
      (selected I f a large x t.val w.val u.val i reached)
  repair t w u i reached :=
    R.match_repair x t.val w.val u.val i (short I L x t w u)
      (selected I f a large x t.val w.val u.val i reached)
  operation t u i _ y z w := by
    obtain ⟨J,T,H⟩ := B.correct.body (action I f q a large L x t u i y z w)
    rw [readSeed] at H
    let y₀ := query I f L x t u i
    let z₀ := action I f q a large L x t u i y z w
    let D := (B.instruments.guess y₀).dilation
    obtain ⟨I₀,V,A⟩ := B.correct.verdict.test z₀
    obtain ⟨e₁,e₂,ok⟩ := V19TargetProofSourceKit.valid fit z₀ J I₀
      (read I f (size x) (b₀ x) z w) H A (V19ResponderProofLabel.blank I f (size x) (b₀ x) z w)
    exact V19RecordProofSource.operation (G₀ x) (b₀ x) (embedding I f a large x (j x) (g x))
      i t.val u.val D (B.correct.guess y₀) J I₀ T V y z w e₁ e₂
      (V19TargetProofSourceKit.components fit z₀) ok

end
end OwfCommit.V19RecordProofData
