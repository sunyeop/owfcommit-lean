import OwfCommit.Arguments.OpeningDevices.API
import OwfCommit.Recording.ResponseSampler.Routines
import OwfCommit.Arguments.OpeningDevices.Cover
import OwfCommit.Extraction.HonestSuffix.Tape

/-! Projected checked terminals on the fixed public input domain. -/
namespace OwfCommit.OpeningDeviceDomainAPI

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

abbrev Component (x : Domain I N) := Fin ((S).componentsPred (size x)+1)
abbrev Repetition (x : Domain I N) := Fin ((S).repetitionsPred (size x)+1)
abbrev Target (x : Domain I N) := Bits (output (size x) 0 + pivots (size x) (d (size x)))
abbrev Tape (x : Domain I N) := PublicTranscript (pivots (size x) (d (size x))) (output (size x) 0)
abbrev Pick (x : Domain I N) :=
  Choice ((Q) x).T (sitesAt I f (size x)) ((Q) x).padded

abbrev duration (x : Domain I N) :=
  let fuel := (G x).precision (b x)
  OpeningDevice.ticks ((Q) x).T (12*(UniformEstimateCutoff.pairs fuel+1)+7) fuel

abbrev Plans (l g k : Domain I N → ℕ) :=
  ∀ x, Component I f x → Repetition I f x → Target (d := d) I x → Pick I f q a large x →
    Tape (d := d) I x → Point →
    Plan (Option (Bits (size x))) (2^memory I a x (l x) (g x)) (k x)

def task (x : Domain I N) (c : Component I f x) (j : Repetition I f x)
    (y : Target (d := d) I x) (p : Pick I f q a large x) (τ : Tape (d := d) I x) :
    Task I f a.sender a.orientation a.bindingExponent (size x) (b x) :=
  ⟨normal I f _ (large.trans x.property),c,j,p,τ,y⟩

structure Bucket (z : Domain I N → ℕ) (M : ℕ) (l g k : Domain I N → ℕ)
    (E : Plans I f q a large l g k) : Prop where
  clock : Num size message (duration I f q a large)
  bounded : ∀ x c j y p τ v, Bounded (E x c j y p τ v) (duration I f q a large x)
  final : ∀ x c j y p τ v, M ≤ size x → (point v).length ≤ z x →
    ∀ {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts),
    Final (rel (G x) (b x) (slice (embedding I f a large x (l x) (g x)))
      (copyStart I.wire f (size x) (componentCopies S (size x) c j)))
      (E x c j y p τ v) (duration I f q a large x)
      (endpoint (G x) (b x) c j ctx θ p τ v y)
  serves : ∀ {Y : Type} {s : Y → ℕ} {u : Y → Word} (w : Y → Domain I N)
    (c : ∀ i, Component I f (w i)) (j : ∀ i, Repetition I f (w i))
    (y : ∀ i, Target (d := d) I (w i)) (p : ∀ i, Pick I f q a large (w i))
    (τ : ∀ i, Tape (d := d) I (w i)) (v : Y → Point),
    Access size message s u w → Num s u (fun i => (c i).val) → Num s u (fun i => (j i).val) →
    Computes s u (fun i => List.ofFn (y i)) →
    Computes s u (fun i => save (p i)) → Computes s u (fun i => pack (τ i)) →
    Computes s u (fun i => point (v i)) →
    (∀ i, M ≤ size (w i)) → (∀ i, (point (v i)).length ≤ z (w i)) →
    Serves s u (fun i => E (w i) (c i) (j i) (y i) (p i) (τ i) (v i))
      (fun i => duration I f q a large (w i)) (fun _ => record)

def Ready (z : Domain I N → ℕ) : Prop :=
  ∃ M : ℕ, ∃ P : Domain I N → ℕ → ℕ → ℕ → Prop, Budget size message P ∧
    ∀ {l g k}, Num size message l → Num size message g → Num size message k →
      (∀ x, P x (l x) (g x) (k x)) →
      ∃ E : Plans I f q a large l g k, Bucket I f q a large z M l g k E

theorem change_context (x : Domain I N) (c : Component I f x) (j : Repetition I f x)
    (y : Target (d := d) I x) (p : Pick I f q a large x) (τ : Tape (d := d) I x)
    (v : Point) {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts) :
    endpoint (G x) (b x) c j ctx θ p τ v y =
      endpoint (G x) (b x) c j (PMF.pure (0 : Fin 1)) 0 p τ v y := by
  rfl

end
end OwfCommit.OpeningDeviceDomainAPI
