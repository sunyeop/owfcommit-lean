import V19FinalProofDomainPublic

/-! Extend the large-input terminal plans and prove their guarded operational laws. -/
namespace OwfCommit.V19FinalProofDomainApply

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
  V19FinalProof.Plans a.sender (org I f q a large (M := M))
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
end OwfCommit.V19FinalProofDomainApply

