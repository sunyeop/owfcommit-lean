import OwfCommit.Arguments.OpeningDevices.DomainAPI

/-! Rebase the component and target inputs when a later call supplies the pick and public tape. -/
namespace OwfCommit.OpeningDeviceDomainLast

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
open OpeningDeviceDomainAPI (Bucket Component Repetition Target Pick Tape duration Plans)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision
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
end OwfCommit.OpeningDeviceDomainLast
