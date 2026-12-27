import OwfCommit.Hashing.TargetReduction.Pairing
import OwfCommit.Recording.ResponseSampler.Option

/-! Classical generation for the optional continuation in both halves of the measured two-stage program. Successful paths preserve the candidate, while the skipped branch takes the same allotted time and records failure. -/
namespace OwfCommit.TargetReductionResume

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth
open TargetReductionSchedule (Num BitCode)
open FairTapeMachine (append)
open MeasuredProgramSpec (record)
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (thenDo)
open ResponseSamplerOption (encode serves)
open ResponseSamplerLocal (bind constant)
open TargetReductionPairing (skip combine)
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
    apply ResponseSamplerOption.replace (A p z G data) _ (fun _ => rfl)
    intro y
    simp only [eq y,Option.elim_some]
  · intro Y s v p G eq
    have zero := skip (d := fun i => d (p i)) (k := fun i => k (p i)) (m := fun i => m (p i))
      G.fit (G.get B)
    apply ResponseSamplerOption.replace zero _ (fun _ => rfl)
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
    Serves r u (fun i => ResponseSamplerLocal.map
      (bind (P i) (t i) (fun y => y.elim (constant none) (Q i)))
      (Option.map (append (x i)))) (fun i => t i+m i) (fun _ => record) :=
  combine candidate (full Q K T B S A)

end
end OwfCommit.TargetReductionResume
