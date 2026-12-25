import V19FinalProofDomainApply
import V19FinalProofDomainLimit
import V19FinalProofCore

/-! Choose one terminal budget for all requests above the uniform length threshold. -/
namespace OwfCommit.V19FinalProofDomainLift

open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19RoutineProofJoin (number plus)
open V19RoutineProofMul (times)
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19RecordProofBudget (Budget)
open V19FinalProof (cover cover_budget)
open ClassicalInteraction
open V19PublicKey (Index)
open V19UniformSender (interpreter width)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff normal)
open V19ResponderProofRoutines (Domain source precision memory embedding)
open V19ResponderProofFlow (size message)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19ResponderProofLink (Final)
open V19FlowProofPlan (Plan Bounded)
open V19FlowProofSpec (record)
open V19MarkedDecomposition (componentCopies)
open V19SelectedSourceIH (copyStart)
open V19FinalProof (Task)
open V19TailProofCode (Point point)
open V19TailProofTape (pack)
open V19PickProofCodec (save)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19ProtectedMiss (sitesAt)
open V19FinishProof (endpoint)
open NativeIHSource (Choice)
open InteractiveHashing (PublicTranscript)
open V19FinalProofDomainAPI (Bucket Component Repetition Target Pick Tape duration Plans Ready task)
open V19FinalProofDomainPack (Input root Packed bundle)
open V19FinalProof (Public Prepared)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19TargetProofWidthsPublic (fingerprint)
open V19TargetProofSchedule (components repetitions)
open V19FinalProofDomainPublic (Cases request rank base present)
open V19FinalProofDomainAPI (change_context)
open V19ResponderProofLocal (constant bounded_constant)
open V19FinalProof (Valid)
open V19FinalProofDomainApply (Big back org data inputs bucket)
open V19FinalProof (Tiny)
open V19PadProofNormalize (Secure)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) {N : ℕ} (large : cutoff I f ≤ N)

local notation "S" => V19Grid.schedule I.wire f
local notation "G" => source I f a large
local notation "b" => precision (d := d) I q a
local notation "Q" => fun x => installed (G x) (b x)

variable {z : Domain I N → ℕ}

theorem project (C : Code I) {M : ℕ} {v : Cases I f q a large → Word}
    (A : Packed size message v) (clock : Num size message (duration I f q a large))
    (H : Prepared (data I f q a large (M := M)) (org I f q a large)
      (inputs I f q a large v) (z ∘ back I f q a large)) :
    Ready I f q a large z := by
  obtain ⟨fit,n,_⟩ := V19ResponderProofResolve.input C N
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
  obtain ⟨clock,v,A,H⟩ := V19FinalProofDomainPublic.data I f q a large C W Z
  obtain ⟨M,small⟩ := V19FinalProofDomainLimit.small (request I f q a large) C W H
  apply project I f q a large C (M := M) A clock
  apply prepare
  · exact V19FinalProofDomainLimit.restrict (request I f q a large) H Subtype.val
  · exact fun x => small x.val x.property

end
end OwfCommit.V19FinalProofDomainLift

