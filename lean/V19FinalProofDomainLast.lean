import V19FinalProofDomainAPI

/-! Rebase the component and target inputs when a later call supplies the pick and public tape. -/
namespace OwfCommit.V19FinalProofDomainLast

open V19StackProofCode (Word)
open V19RoutineProofCalc
open V19RoutineProofJoin (number plus)
open V19RoutineProofMul (times)
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19TargetProofEnvelope (extend)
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
open V19FinalProofDomainAPI (Bucket Component Repetition Target Pick Tape duration Plans)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule V19FiniteGateCompiler.precision
set_option maxHeartbeats 2000000
set_option maxRecDepth 3400

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {q : ℕ+} {a : Request interpreter} {N : ℕ} {large : cutoff I f ≤ N}
    {z l g k : Domain I N → ℕ} {M : ℕ} {E : Plans I f q a large l g k}
    {T : Type} {r : T → ℕ} {u : T → Word}

theorem last (B : Bucket I f q a large z M l g k E)
    (w : T → Domain I N) (c : ∀ x, Component I f (w x)) (j : ∀ x, Repetition I f (w x))
    (y : ∀ x, Target (d := d) I (w x))
    (A : Access size message r u w) (C : Num r u (fun x => (c x).val))
    (J : Num r u (fun x => (j x).val)) (Y : Computes r u (fun x => List.ofFn (y x)))
    (valid : ∀ x, M ≤ size (w x))
    {X : Type} {s : X → ℕ} {v : X → Word} (h : X → T)
    (p : ∀ x, Pick I f q a large (w (h x))) (τ : ∀ x, Tape (d := d) I (w (h x))) (t : X → Point)
    (U : Access r u s v h) (P : Computes s v (fun x => save (p x)))
    (V : Computes s v (fun x => pack (τ x))) (L : Computes s v (fun x => point (t x)))
    (short : ∀ x, (point (t x)).length ≤ z (w (h x))) :
    Serves s v (fun x => E (w (h x)) (c (h x)) (j (h x)) (y (h x)) (p x) (τ x) (t x))
      (fun x => duration I f q a large (w (h x))) (fun _ => record) :=
  B.serves (w ∘ h) (fun x => c (h x)) (fun x => j (h x)) (fun x => y (h x))
    p τ t (A.trans U) (U.get C) (U.get J) (U.get Y) P V L (fun x => valid (h x)) short

end
end OwfCommit.V19FinalProofDomainLast

