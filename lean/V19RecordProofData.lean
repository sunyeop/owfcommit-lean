import V19RecordProofShort
import V19RecordProofEval
import V19RecordProofPhysical
import V19RecordProofDomain
import V19TargetProofSourceBoard
import V19EndLiftProofSource

/-! A source controller works on ordinary sender storage. The two
certificates state the measured binary effect and the action of its
coherently tagged trial on the inner bank. -/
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

abbrev m (x : M₀) := (G₀ x).precision (b₀ x)
abbrev padded (x : M₀) := (installed (G₀ x) (b₀ x)).padded
abbrev seed (d : ℕ → ℕ) (x : M₀) :=
  V19SourceExtraction.fingerprintBits (d (size x)) (precision (d := d) I q a x)
abbrev pre := Query L (copies I f)
abbrev act := Enquiry L (copies I f) (m I f q a large)
  (padded I f q a large) (seed I q a d)
abbrev devices := Board L (copies I f) (m I f q a large)
  (fun x => width a.sender (size x)) size b₀ (padded I f q a large) (seed I q a d)

local notation "Y₀" => pre I f L
local notation "Z₀" => act I f q a large L
local notation "D₀" => devices I f q a large L
local notation "s₀" => seed I q a d

def useSeed (z : Z₀) := basis (s₀ z.q.x) z.tape

structure Correct (A : D₀) : Prop where
  guess : ∀ y : Y₀, (A.guess y).dilation.initᴴ * (A.guess y).dilation.accept *
      (A.guess y).dilation.init =
    sourceGuessEffect I f (G₀ y.x).circuit (size y.x)
      (normal I f _ (large.trans y.x.property))
      (V19HeavyInstalledEstimate.component I f (size y.x) y.i)
      y.i a.orientation y.t.val y.h.val
  body : ∀ z : Z₀, ∃ J, Factors (bank (G₀ z.q.x)) J
      (trial (G₀ z.q.x) (b₀ z.q.x) z.q.i z.q.t.val z.q.h.val) ∧
    Tagged (A.trial z) rfl J (fun o => code (size z.q.x) (b₀ z.q.x)
      (read I f (size z.q.x) (b₀ z.q.x) z.index (useSeed I f q a large L z) (some o)))
  verdict : Verifies A

structure Bundle where
  instruments : D₀
  headCode : Y₀ → Word
  argCode : Z₀ → Word
  packed : Packed size message headCode
  active : LocalInput size message argCode
  generated : Generates instruments size message headCode argCode
  correct : Correct I f q a large L instruments

end
end OwfCommit.V19RecordProofData
