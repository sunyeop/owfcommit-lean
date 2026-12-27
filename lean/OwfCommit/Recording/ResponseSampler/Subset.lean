import OwfCommit.Recording.ResponseSampler.Round
import OwfCommit.Recording.Roots.CommonPhysicalRoot

/-! The live relation records the exact label predicate on which continuation equality is needed. -/
namespace OwfCommit.ResponseSamplerSubset

open ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open ResponseSamplerLink
open ResponseSamplerEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening PrivateStopping
open HeavyParentInstrument EffectBound UniformCollision
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerDriver (Driver Record Emitted Saved packet row saved emit before)
open BranchExecution FirstHitContinuation
open private OwfCommit.UniformCollision.replyTo OwfCommit.UniformCollision.routeStep
  OwfCommit.UniformCollision.arrivalRoute OwfCommit.UniformCollision.maskCode
  OwfCommit.UniformCollision.stepCode OwfCommit.UniformCollision.nativeStep from OwfCommit.Binding.Reduction.UniformCollision
open HeavyPrefixWorkspace (tree fixed successors)
open CommonPhysicalRoot (masks)


variable {X Y α β : Type} {d D k t s : ℕ}

def Tracks (before after : Relation d D) (f : X → α) (good : X → Prop)
    (P : Plan (Option α) D k) (t : ℕ) (W : Program (Option X) d) : Prop :=
  ∀ (A : Option X → Operator d) (B : Option α → Operator D), A none = 0 → B none = 0 →
    (∀ x, good x → after (A (some x)) (B (some (f x)))) → before (pull W A) (eval P t [] B)

variable {R S T : Relation d D} {f : X → α} {g : Y → β}
    {good : X → Prop} {next : Y → Prop}
    {P : Plan (Option α) D k} {W : Program (Option X) d}
    {Q : Option α → Plan (Option β) D k} {V : Option X → Program (Option Y) d}

theorem pure (x : X) (hx : good x) :
    Tracks R R f good (constant (k := k) (some (f x))) t (Program.pure (some x) d) := by
  intro A B _ _ h
  rw [pull_constant,eval_constant]
  exact h x hx

theorem Tracks.bind (a : Tracks R S f good P t W)
    (v : V none = Program.pure none _) (q : Q none = constant none)
    (b : ∀ x, good x → Tracks S T g next (Q (some (f x))) s (V (some x))) :
    Tracks R T g next (ResponseSamplerLocal.bind P t Q) (t+s) (W.continueWith V) := by
  intro A B ha hb h
  rw [pull_continueWith,eval_bind]
  exact a _ _ (by rw [v,pull_constant,ha]) (by rw [q,eval_constant,hb])
    (fun x hx => b x hx _ _ ha hb h)

theorem Tracks.read {Q' : Option α → Plan (Option Y) D k} (a : Tracks R S f good P t W)
    (v : V none = Program.pure none _) (q : Q' none = constant none)
    (b : ∀ x, good x → Final S (Q' (some (f x))) s (V (some x))) :
    Final R (ResponseSamplerLocal.bind P t Q') (t+s) (W.continueWith V) := by
  intro test ht
  rw [pull_continueWith,eval_bind]
  exact a _ _ (by simp [v,pull_constant,ht]) (by simp [q,ht]) (fun x hx => b x hx test ht)

theorem all (a : Live R S f P t W) : Tracks R S f (fun _ => True) P t W :=
  fun A B ha hb h => a A B ha hb (fun x => h x trivial)

theorem Tracks.forget (a : Tracks R S f good P t W) : Live R S f P t W :=
  fun A B ha hb h => a A B ha hb (fun x _ => h x)

theorem Tracks.change (a : Tracks R S f good P t W)
    (z : S 0 0) (v : Option X → Option Y) (q : Option α → Option β)
    (empty : v none = none) (no : q none = none)
    (ok : ∀ x, q (some (f x)) = (v (some x)).map g)
    (step : ∀ x, good x → ∀ y, v (some x) = some y → next y) :
    Tracks R S g next (ResponseSamplerLocal.map P q) t (route W v) := by
  intro A B ha hb h
  rw [pull_route,eval_map]
  apply a
  · exact (congrArg A empty).trans ha
  · exact (congrArg B no).trans hb
  intro x hx
  simp only [Function.comp_apply,ok]
  cases eq : v (some x) with
  | none => simpa only [Option.map_none,ha,hb] using z
  | some y => exact h y (step x hx y eq)

theorem routed {Z : Type} {U : Program Z d} {v : Z → Option X}
    (a : Tracks R S f good P t (route U v)) :
    Tracks R S f good P t (U.continueWith fun x => Program.pure (v x) d) := by
  intro A B ha hb linked
  rw [pull_continueWith]
  simp only [pull_constant]
  exact a A B ha hb linked

theorem eval_eq {P : Plan X d k} {A B : X → Operator d} (t : ℕ)
    (ok : ∀ h : List (Bits k), h.length = t → A (P.output h) = B (P.output h)) :
    eval P t [] A = eval P t [] B := by
  suffices aux : ∀ s (h : List (Bits k)), h.length + s = t → eval P s h A = eval P s h B from
    aux t [] (by simp)
  intro s h len
  induction s generalizing h with
  | zero => exact ok h len
  | succ s ih =>
    have step (x : Bits k) := ih (h ++ [x]) (by simp; omega)
    rw [eval,eval]
    cases P.word h <;> simp only [step]


end
end OwfCommit.ResponseSamplerSubset
