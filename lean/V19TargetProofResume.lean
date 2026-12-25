import V19TargetProofPairing
import V19ResponderProofOption

/-! Classical generation for the optional continuation in both halves of the measured two-stage program. Successful paths preserve the candidate, while the skipped branch takes the same allotted time and records failure. -/
namespace OwfCommit.V19TargetProofResume

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth
open V19TargetProofSchedule (Num BitCode)
open V19FairTapeMachine (append)
open V19FlowProofSpec (record)
open V19FlowProofPlan (Plan)
open V19ResponderProofData (Serves Access)
open V19ResponderProofCompose (thenDo)
open V19ResponderProofOption (encode serves)
open V19ResponderProofLocal (bind constant)
open V19TargetProofPairing (skip combine)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r a b t m d k : X → ℕ} {u : X → Word}
    {α : X → Type} {enc : ∀ i, α i → Word} {o : ∀ i, Option (α i)}
    {P : ∀ i, Plan (Option (α i)) (d i) (k i)}
    {x : ∀ i, Bits (a i)}
    (Q : ∀ i, α i → Plan (Option (Bits (b i))) (d i) (k i))

def Available (r : X → ℕ) (u : X → Word) (m : X → ℕ) (enc : ∀ i, α i → Word) : Prop :=
  ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (p : Y → X) (z : ∀ y, α (p y)),
    Access r u s v p → Computes s v (fun y => enc (p y) (z y)) →
      Serves s v (fun y => Q (p y) (z y)) (fun y => m (p y)) (fun _ => record)

theorem branch (h : Fits r u) (B : Num r u b)
    (E : Computes r u (fun i => encode (enc i) (o i))) (A : Available Q r u m enc) :
    Serves r u (fun i => (o i).elim (constant none) (Q i)) m (fun _ => record) := by
  apply serves (e := enc) (o := o) h E
  · intro Y s v p z G eq data
    apply V19ResponderProofOption.replace (A p z G data) _ (fun _ => rfl)
    intro y
    simp only [eq y,Option.elim_some]
  · intro Y s v p G eq
    have zero := skip (d := fun i => d (p i)) (k := fun i => k (p i)) (m := fun i => m (p i))
      G.fit (G.get B)
    apply V19ResponderProofOption.replace zero _ (fun _ => rfl)
    intro y
    simp only [eq y,Option.elim_none]

theorem full (K : Num r u k) (T : Num r u t) (B : Num r u b)
    (S : Serves r u P t (fun i => encode (enc i))) (A : Available Q r u m enc) :
    Serves r u (fun i => bind (P i) (t i) (fun y => y.elim (constant none) (Q i)))
      (fun i => t i+m i) (fun _ => record) := by
  apply thenDo (fun i (y : Option (α i)) => y.elim (constant none) (Q i)) S K T
  intro Y s v p hist G _ _ data
  apply branch (fun y => Q (p y)) (enc := fun y => enc (p y))
    (o := fun y => (P (p y)).output (hist y)) G.fit (G.get B) data
  intro Z w z j y H V
  exact A _ _ (G.trans H) V

theorem continued (K : Num r u k) (T : Num r u t) (B : Num r u b)
    (S : Serves r u P t (fun i => encode (enc i))) (A : Available Q r u m enc)
    (candidate : BitCode r u x) :
    Serves r u (fun i => V19ResponderProofLocal.map
      (bind (P i) (t i) (fun y => y.elim (constant none) (Q i)))
      (Option.map (append (x i)))) (fun i => t i+m i) (fun _ => record) :=
  combine candidate (full Q K T B S A)

end
end OwfCommit.V19TargetProofResume
