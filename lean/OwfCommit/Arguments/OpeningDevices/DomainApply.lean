import OwfCommit.Arguments.OpeningDevices.DomainPublic

/-! Extend the large-input terminal plans and prove their guarded operational laws. -/
namespace OwfCommit.OpeningDeviceDomainApply

open StackProgramCode (Word)
open WordAlgorithmCalc
open WordAlgorithmJoin (number plus)
open WordAlgorithmMul (times)
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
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
open OpeningDeviceDomainAPI (Bucket Component Repetition Target Pick Tape duration Plans Ready task)
open OpeningDeviceDomainPack (Input root Packed bundle)
open OpeningDevice (Public Prepared)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open TargetReductionWidthsPublic (fingerprint)
open TargetReductionSchedule (components repetitions)
open OpeningDeviceDomainPublic (Cases request rank base present)
open OpeningDeviceDomainAPI (change_context)
open ResponseSamplerLocal (constant bounded_constant)
open OpeningDevice (Valid)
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
abbrev Big (M : ℕ) := {x : Cases I f q a large // M ≤ rank I f q a large x}

variable {M : ℕ} {z l g k : Domain I N → ℕ}

abbrev back (x : Big I f q a large M) : Domain I N := x.val.x.x
abbrev org (x : Big I f q a large M) := size (back I f q a large x)
abbrev data (x : Big I f q a large M) := request I f q a large x.val
abbrev inputs (v : Cases I f q a large → Word) (x : Big I f q a large M) := v x.val

def select (x : Domain I N) (c : Component I f x) (j : Repetition I f x)
    (y : Target (d := d) I x) (p : Pick I f q a large x) (τ : Tape (d := d) I x)
    (h : M ≤ size x) : Big I f q a large M :=
  ⟨⟨⟨x,c,j,y⟩,p,τ⟩,h⟩

local notation "D" => Big I f q a large M
local notation "π" => back I f q a large (M := M)

abbrev Table (M : ℕ) (l g k : Domain I N → ℕ) :=
  OpeningDevice.Plans a.sender (org I f q a large (M := M))
    (l ∘ back I f q a large) (g ∘ back I f q a large) (k ∘ back I f q a large)
def extend (E : Table I f q a large M l g k) : Plans I f q a large l g k :=
  fun x c j y p τ h =>
    if hx : M ≤ size x then E (select I f q a large x c j y p τ hx) h else constant none

theorem bucket (clock : Num size message (duration I f q a large))
    {v : Cases I f q a large → Word} (A : Packed size message v)
    {E : Table I f q a large M l g k}
    (U : Valid (data I f q a large)
      (org I f q a large) (inputs I f q a large v) (z ∘ back I f q a large)
      (l ∘ back I f q a large) (g ∘ back I f q a large) (k ∘ back I f q a large) E) :
    Bucket I f q a large z M l g k (extend I f q a large E) := by
  refine ⟨clock,?_,?_,?_⟩
  · intro x c j y p τ t
    rw [extend]
    split
    · rename_i h
      exact U.bounded (select I f q a large x c j y p τ h) t
    · exact bounded_constant _ _
  · intro x c j y p τ t h short contexts ctx θ
    rw [extend,dite_eq_left h,change_context I f q a large]
    let i := componentCopies S (size x) c j
    apply U.final (select I f q a large x c j y p τ h) t short (copyStart I.wire f (size x) i)
    change i.val * (S).copies.span (size x) <
      (if (S).normal (size x) then (S).copies.count (size x) * (S).copies.span (size x) else 1)
    rw [ite_eq_left (normal I f _ (large.trans x.property))]
    exact Nat.mul_lt_mul_of_pos_right i.isLt (Nat.succ_pos _)
  · intro Y s u w c j y p τ t U₀ C J T P R Z h short
    let f₀ := fun i => select I f q a large (w i) (c i) (j i) (y i) (p i) (τ i) (h i)
    have U₁ := A.access (fun i => (f₀ i).val) U₀ C J T P R
    have access : Access (org I f q a large) (inputs I f q a large v) s u f₀ :=
      ⟨U₁.fit,U₁.scale,U₁.read⟩
    have eq : (fun i => extend I f q a large E (w i) (c i) (j i) (y i) (p i) (τ i) (t i)) =
        (fun i => E (f₀ i) (t i)) := by
      funext i
      rw [extend,dite_eq_left (h i)]
    rw [eq]
    exact U.serves f₀ t access Z short

end
end OwfCommit.OpeningDeviceDomainApply
