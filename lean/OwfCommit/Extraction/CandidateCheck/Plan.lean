import OwfCommit.Recording.RepairOperations.Step
import OwfCommit.Recording.ResponseSampler.Loop
import OwfCommit.Extraction.CHV.SharedTerminal

/-! Two ordered public positions on the same source tape. -/

namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open NativeIHSource (Choice)
open ResponseSamplerLoop (loop)

structure Scheme (α : Type) (padded estimates seeds D k : ℕ) where
  steps : Steps padded estimates seeds D k
  first : Fin estimates → Fin padded → Fin seeds → Plan (Bool × Option α) D k
  firstTime : ℕ
  last : Plan (Option α) D k
  lastTime : ℕ

variable {α : Type} {padded estimates seeds D k T sites : ℕ}
  (A : Scheme α padded estimates seeds D k)

namespace Scheme

def tick (tape : ℕ → Fin padded) (j : ℕ) (live : Bool) : Plan Bool D k :=
  if live then A.steps.step (tape j) else constant false

def walk (tape : ℕ → Fin padded) (n : ℕ) : Plan Bool D k :=
  loop true A.steps.cost (A.tick tape) n

def endRead : Plan (Option α) D k :=
  bind A.steps.estimate A.steps.estimateTime fun a =>
    if a.isSome then A.last else constant none

def endTime : ℕ := A.steps.estimateTime + A.lastTime

def beginRead (c : Fin padded) : Plan (Bool × Option α) D k :=
  bind A.steps.estimate A.steps.estimateTime fun a =>
    match a with
    | none => constant (false,none)
    | some e => bind A.steps.seed A.steps.seedTime (A.first e c)

def beginTime : ℕ := A.steps.estimateTime + (A.steps.seedTime + A.firstTime)

def travel (tape : ℕ → Fin padded) (n : ℕ) (Q : Plan (Option α) D k) :
    Plan (Option α) D k :=
  bind (A.walk tape n) (n * A.steps.cost) (fun b => if b then Q else constant none)

def suffix (tape : ℕ → Fin padded) (n : ℕ) := A.travel tape n A.endRead

def middle (c : Fin padded) (tape : ℕ → Fin padded) (n : ℕ) : Plan (Option α) D k :=
  bind (A.beginRead c) A.beginTime fun q =>
    if q.1 then A.suffix tape n else constant q.2

def core (tape : ℕ → Fin padded) (i gap : ℕ) :=
  A.travel tape i (A.middle (tape i) (fun j => tape (i+1+j)) gap)

def coreTime (i gap : ℕ) :=
  i*A.steps.cost + (A.beginTime + (gap*A.steps.cost + A.endTime))

def time (T : ℕ) := T*A.steps.cost + (A.beginTime + A.endTime)

def publicTape (p : Choice T sites padded) (j : ℕ) : Fin padded :=
  if h : j < T then p.schedule ⟨j,h⟩ else p.source

def gap (p : Choice T sites padded) := p.slots.2.val - (p.slots.1.val + 1)

def plan (p : Choice T sites padded) : Plan (Option α) D k :=
  bind (A.core (publicTape p) p.slots.1.val (gap p))
    (A.coreTime p.slots.1.val (gap p)) constant

theorem timeEq (p : Choice T sites padded) :
    A.time T = A.coreTime p.slots.1.val (gap p) +
      ((T - (p.slots.1.val + gap p))*A.steps.cost) := by
  have eq : (T - (p.slots.1.val + gap p)) + (p.slots.1.val + gap p) = T := by
    have ord := p.ordered
    unfold gap
    omega
  have mul := congrArg (· * A.steps.cost) eq
  simp only [Nat.add_mul] at mul
  unfold time coreTime
  omega

theorem eval_plan (p : Choice T sites padded) (E : Option α → Operator D) :
    eval (A.plan p) (A.time T) [] E =
      eval (A.core (publicTape p) p.slots.1.val (gap p))
        (A.coreTime p.slots.1.val (gap p)) [] E := by
  rw [plan,A.timeEq p,eval_bind]
  simp only [eval_constant]

structure Bounds : Prop where
  steps : A.steps.Bounds
  first : ∀ e c g, Bounded (A.first e c g) A.firstTime
  last : Bounded A.last A.lastTime

theorem bounded_travel (ok : A.Bounds) (tape : ℕ → Fin padded) (n : ℕ)
    {Q : Plan (Option α) D k} {t : ℕ} (h : Bounded Q t) :
    Bounded (A.travel tape n Q) (n*A.steps.cost + t) := by
  apply bounded_bind
  · apply ResponseSamplerLoop.bounded
    intro j _ b
    cases b
    · exact bounded_constant _ _
    · exact A.steps.bounded_step ok.steps _
  · intro b
    cases b
    · exact bounded_constant _ _
    · exact h

theorem bounded (ok : A.Bounds) (p : Choice T sites padded) :
    Bounded (A.plan p) (A.time T) := by
  rw [plan,A.timeEq p]
  apply bounded_bind _ _ _ _ (fun _ => bounded_constant _ _)
  apply A.bounded_travel ok
  apply bounded_bind
  · apply bounded_bind _ _ _ ok.steps.estimate
    intro a
    cases a with
    | none => exact bounded_constant _ _
    | some e => exact bounded_bind _ _ _ ok.steps.seed (ok.first _ _)
  · rintro ⟨b,v⟩
    cases b
    · exact bounded_constant _ _
    · apply A.bounded_travel ok
      apply bounded_bind _ _ _ ok.steps.estimate
      intro a
      cases a
      · exact bounded_constant _ _
      · exact ok.last

end Scheme

end
end OwfCommit.CandidateCheck
