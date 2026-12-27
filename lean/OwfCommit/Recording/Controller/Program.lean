import OwfCommit.Recording.Controller.Device
import OwfCommit.Recording.Controller.Fresh

/-! Pair each measured guess with a tagged trial and a coherent
verdict on a second invocation. All lengths are set on the original
public domain. -/
namespace OwfCommit.RecorderControllerProgram

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open TargetReductionSchedule (Num)
open ResponseSamplerData (Access Serves)
open RecorderControllerBudget (Budget Space Enough)
open RecorderControllerKit (Kit Uniform)
open AdaptiveTrial (Device Built)
open GuessCircuitCompile (Emits)
open RepairOperation (label)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Type} {r p n : X → ℕ} {u : X → Word}
  {f : Y → X} {a : Z → Y}

structure Devices (p n : X → ℕ) (f : Y → X) (a : Z → Y) where
  guess : ∀ y, GuessCircuitCompile.Device (2^p (f y))
  trial : ∀ z, Device (p (f (a z))) (n (f (a z)))
  test : ∀ z, Device (p (f (a z))) 1

variable (B : Devices p n f a)

structure Generates (r : X → ℕ) (u : X → Word) (v : Y → Word) (w : Z → Word) : Prop where
  memory : Num r u p
  bits : Num r u n
  query : Access r u (r ∘ f) v f
  request : Access (r ∘ f) v (r ∘ (f ∘ a)) w a
  guess : Emits (r ∘ f) v B.guess
  trial : Built (r ∘ (f ∘ a)) w B.trial
  test : Built (r ∘ (f ∘ a)) w B.test

def Sized (x : X) (j g k : ℕ) : Prop :=
  RecorderControllerBudget.room f B.guess x j g k ∧
    RecorderControllerBudget.limit (f ∘ a) B.trial B.test x j g k

variable {v : Y → Word} {w : Z → Word} {j g k t : X → ℕ}
  (A : Generates B r u v w)

include A in
theorem budget (H : Fits r u) (R : Num r u r) : Budget r u (Sized B) := by
  have Q := A.query.trans A.request
  exact (RecorderControllerBudget.device f H R A.query (A.query.get A.memory) A.guess).join
    (RecorderControllerBudget.budget (f ∘ a) H R Q (Q.get A.memory) (Q.get A.bits)
      A.trial A.test) H

structure Allocation (j g k : X → ℕ) : Prop where
  size : ∀ x, Sized B x (j x) (g x) (k x)
  left : ∀ x, 2*(j x+2) ≤ k x
  right : ∀ x, 2*(g x+2) ≤ k x

variable {B} (h : Allocation B j g k)

include h in
theorem Allocation.space (y : Y) : Space (B.guess y) (j (f y)) (g (f y)) (k (f y)) :=
  (h.size (f y)).1 y rfl

include h in
theorem Allocation.enough (z : Z) :
    Enough (B.trial z) (B.test z) (j (f (a z))) (g (f (a z))) (k (f (a z))) :=
  (h.size (f (a z))).2 z rfl

def Allocation.kit (z : Z) :=
  RecorderControllerBudget.kit h.enough (fun z => h.left (f (a z))) (fun z => h.right (f (a z))) z

variable (J : Num r u j) (G : Num r u g) (K : Num r u k)

include A h J G K in
theorem uniform : Uniform (r ∘ (f ∘ a)) w h.kit := by
  have Q := A.query.trans A.request
  exact RecorderControllerBudget.emit h.enough (fun z => h.left (f (a z))) (fun z => h.right (f (a z)))
    (Q.get A.memory) (Q.get J) (Q.get G) (Q.get K) (Q.get A.bits) A.trial A.test

include A h J G K in
theorem serves (T : Num r u t) :
    Serves (r ∘ f) v (fun y => ((h.space y).run (t (f y))).plan)
      (fun y => 12*(t (f y)+1)+7) (fun _ => label) :=
  RecorderControllerBudget.serves h.space A.query.fit
    (A.query.get A.memory) (A.query.get J) (A.query.get G) (A.query.get K)
    (A.query.get T) A.guess

end
end OwfCommit.RecorderControllerProgram
