import OwfCommit.Recording.RepairOperations.Cap
import OwfCommit.Recording.ResponseSampler.Loop

/-! Compose measured kernels at their declared clocks only. -/
namespace OwfCommit.RepairOperation

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open WordAlgorithmFlush WordAlgorithmRelease WordAlgorithmMul
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Access Serves)
open ResponseSamplerCompose (thenDo fixed)
open ResponseSamplerOption (encode)
open ResponseSamplerLocal (constant bind)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

open ResponseSamplerLoop (loop Iterate)

variable {X : Type} {r k d t n : X → ℕ} {u : X → Word}
  {α : X → Type} {P Q : ∀ x, Plan (α x) (d x) (k x)}
  {enc : ∀ x, α x → Word} {b : X → Bool}

theorem choosePlan (test : Computes r u (fun x => [b x]))
    (yes : Serves r u P t enc) (no : Serves r u Q t enc) :
    Serves r u (fun x => if b x then P x else Q x) t enc := by
  let tag := fun x => if b x then some () else none
  have code : Computes r u (fun x => [(tag x).isSome]) := by
    apply test.output
    intro x
    unfold tag
    cases b x <;> rfl
  apply ResponseSamplerOption.servesFlag (o := tag) code
  · intro Y s v a f R eq
    apply ResponseSamplerOption.replace (yes.pull R) _ (fun _ => rfl)
    intro i
    have h := eq i
    by_cases ok : b (a i) = true
    · exact ite_eq_left ok
    · simp [tag,ok] at h
  · intro Y s v a R eq
    apply ResponseSamplerOption.replace (no.pull R) _ (fun _ => rfl)
    intro i
    have h := eq i
    by_cases ok : b (a i) = true
    · simp [tag,ok] at h
    · exact ite_eq_right ok

theorem counted {step : ∀ x, ℕ → Plan Bool (d x) (k x)}
    (fit : Fits r u) (N : Computes r u (digits n)) (K : Computes r u (digits k))
    (T : Computes r u (digits t))
    (exec : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (i : Y → ℕ), Access r u s v a → (∀ y, i y < n (a y)) → Computes s v (digits i) →
      Serves s v (fun y => step (a y) (i y)) (fun y => t (a y)) (fun _ b => [b])) :
    Serves r u (fun x => loop true (t x)
      (fun i b => if b then step x i else constant false) (n x))
      (fun x => n x*t x) (fun _ b => [b]) := by
  apply ResponseSamplerLoop.serves
  refine ⟨N,K,T,literal fit [true],⟨fun _ => 1,const r 1,fun _ _ _ _ _ => le_rfl⟩,?_⟩
  intro Y s v a i f R le I F
  exact choosePlan F (exec a i R le I) (fixed (literal R.fit [false]))

variable {p T m l g : X → ℕ}
  (A : ∀ x, Build (T x) (m x) (l x) (g x) (p x) (k x))

variable {A}

theorem Available.seed (H : Available A r u) :
    Serves r u (fun x => (A x).script.steps.seed) (fun _ => 1)
      (fun x z => List.ofFn ((route (A x).seedEq).symm z)) where
  command a h R B _ := (uniform_draw (h := h) (fun y => route (A (a y)).seedEq)
    R.fit (R.get H.memory) (R.get H.seedBits) ⟨R.get H.width,B.count,B.data⟩).1
  output a h R B _ := (uniform_draw (h := h) (fun y => route (A (a y)).seedEq)
    R.fit (R.get H.memory) (R.get H.seedBits) ⟨R.get H.width,B.count,B.data⟩).2

theorem Available.step (H : Available A r u) {Y : Type} {s : Y → ℕ} {v : Y → Word}
    (a : Y → X) (c : ∀ i, Fin (m (a i))) (R : Access r u s v a)
    (C : Computes s v (digits fun i => (c i).val)) :
    Serves s v (fun i => (A (a i)).script.steps.step (c i))
      (fun i => (A (a i)).script.steps.cost) (fun _ b => [b]) := by
  simp only [Steps.step,Steps.cost]
  apply thenDo _ (H.estimate.pull R) (R.get H.width) (R.get H.estimateTime)
  intro Z t w p h B _ _ E
  let L := R.trans B
  let o := fun j => (A (a (p j))).estimate.output (h j)
  apply ResponseSamplerOption.serves (o := o)
    (e := fun j (e : Fin (l (a (p j)))) => digits (fun _ : Unit => e.val) ()) B.fit E
  · intro Z' t' w' p' f B' eq E'
    have eq' (i) : (A (a (p (p' i)))).estimate.output (h (p' i)) = some (f i) := eq i
    simp only [eq']
    let G := L.trans B'
    apply thenDo _ (H.seed.pull G) (G.get H.width) (number G.fit 1)
    intro M s' v' a' z G' _ _ Z'
    exact H.operation _ (fun i => f (a' i)) (fun i => c (p (p' (a' i)))) _
      (G.trans G') (G'.get E') (G'.get (B'.get (B.get C))) Z'
  · intro Z' t' w' p' B' eq
    have eq' (i) : (A (a (p (p' i)))).estimate.output (h (p' i)) = none := eq i
    simp only [eq']
    exact fixed (literal B'.fit [false])

end
end OwfCommit.RepairOperation
