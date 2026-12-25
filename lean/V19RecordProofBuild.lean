import V19GuessProofQuery
import V19ParentProofFamily
import V19BootProofAccess
import V19RecordProofData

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
open V19PadProofNormalize (Secure)
open V19TargetProofCalibration (input)
open V19RecordProofRequest (slot pack)
open V19RoutineProofJoin (number plus)
open V19RoutineProofMul (times)

theorem build {Z : M₀ → ℕ} (hf : Secure f) (C : Code I) (W : WidthCode d)
    (cap : Bounds I f a large L Z) : Nonempty (Bundle I f q a large L) := by
  obtain ⟨H,V⟩ := input I N C
  have nrm := fun x : M₀ => normal I f _ (large.trans x.property)
  have sizes := V19TargetProofInputs.data I f q a C W H V
  have clocks := V19TargetProofWidthsPublic.widths I f q a C W H V
  have rooms := V19TargetProofCalibration.data I f q a N large C W (number H 0) (number H 0)
  have base := V19BootProofAccess.memoryWidth a.sender H V
  have E : Num size message (V19TargetProofSourceKit.Clock ∘ m₀) :=
    plus H (times H (number H 2) (plus H clocks.pairs (number H 1))) (number H 1)
  obtain ⟨v,P⟩ := pack H V cap.cap sizes.copies
  obtain ⟨w,T⟩ := slot V E P rooms.padded rooms.seeds
  obtain ⟨A,issued,eq⟩ := V19GuessProofQuery.source I f q a hf C W nrm H V V P.code
  have U := T.branch.base
  have tiny (z : Z₀) := (cap.enough z.q).trans (cap.small z.q.x)
  have seeds : V19RoutineProofCalc.Computes (V19RecordProofRequest.ticks size) w
      (fun z : Z₀ => List.ofFn ((basis _).symm (useSeed I f q a large L z))) := by
    simpa only [useSeed,Equiv.symm_apply_apply] using T.tape
  obtain ⟨B,gates,body⟩ := V19ParentProofFamily.label
    (i := fun z : Z₀ => z.q.i) (t := fun z : Z₀ => z.q.t.val) (c := fun z : Z₀ => z.q.h.val)
    (z := fun z : Z₀ => z.index) (seed := useSeed I f q a large L)
    I f q a (fun z : Z₀ => size z.q.x) (fun z => nrm z.q.x)
    hf C W U.fit (U.get V) (U.get V) T.branch.site T.branch.history T.branch.ctrl tiny T.site seeds
  obtain ⟨V₀,gen,ver⟩ := V19TargetProofSourceKit.generate P T A B H V
    clocks.precision clocks.pairs base sizes.label issued gates
  exact ⟨⟨⟨A,B,V₀⟩,v,w,P,T,gen,⟨eq,body,ver⟩⟩⟩

end
end OwfCommit.V19RecordProofData
