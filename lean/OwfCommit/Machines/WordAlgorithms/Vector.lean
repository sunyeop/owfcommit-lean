import OwfCommit.Machines.WordAlgorithms.Compare

/-! Encode and project finite tuples of natural numbers. Select an instruction by its fixed tag. -/
namespace OwfCommit.WordAlgorithmVector

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
open WordAlgorithmInvoke
open WordAlgorithmJoin
open WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair StackProgramSplit
open WordAlgorithmCompare
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def vector : (m : ℕ) → (Fin m → ℕ) → Word
  | 0, _ => []
  | m+1, f => pack (f 0) (vector m (fun i => f i.succ))

variable {X : Type} {r : X → ℕ} {u : X → Word}

theorem assemble {m : ℕ} (input : Fits r u) {f : X → Fin m → ℕ}
    (cells : ∀ j, Computes r u (digits fun x => f x j)) :
    Computes r u (fun x => vector m (f x)) := by
  induction m with
  | zero => exact WordAlgorithmRelease.erase input
  | succ m ih =>
    exact WordAlgorithmPair.mk input (cells 0)
      (ih (f := fun x i => f x i.succ) (fun i => cells i.succ))

theorem project {m : ℕ} {f : X → Fin m → ℕ}
    (input : Fits r (fun x => vector m (f x))) (i : Fin m) :
    Computes r (fun x => vector m (f x)) (digits fun x => f x i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have h : Fits r (pair (fun x => f x 0) (fun x => vector m (fun j => f x j.succ))) := input
    cases i using Fin.cases with
    | zero => exact WordAlgorithmPair.head h
    | succ j =>
      have U := WordAlgorithmPair.tail h
      exact U.seq (ih (f := fun x k => f x k.succ) (fits_of_computes U h) j)

theorem bounded {m : ℕ} {f : X → Fin m → ℕ} (h : ∀ i, Poly r (fun x => f x i)) :
    Fits r (fun x => vector m (f x)) := by
  induction m with
  | zero => exact const r 0
  | succ m ih =>
    exact WordAlgorithmPair.bounded (h 0)
      (ih (f := fun x i => f x i.succ) (fun i => h i.succ))

theorem eqWord {a b : X → ℕ} {v w : X → Word} (input : Fits r u)
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (Y : Computes r u v) (N : Computes r u w) :
    Computes r u (fun x => if a x = b x then v x else w x) := by
  have M := plus input (minus input A B) (minus input B A)
  apply (selectWord input M N Y).output
  intro x
  split_ifs <;> first | rfl | omega

variable {J : Type} [DecidableEq J] {tag : J → ℕ} {idx : X → J} {v : J → X → Word}

theorem dispatch (input : Fits r u) (inj : Function.Injective tag)
    (read : Computes r u (digits fun x => tag (idx x))) (ops : ∀ j, Computes r u (v j))
    (js : List J) :
    Computes r u (fun x => if idx x ∈ js then v (idx x) x else []) := by
  classical
  induction js with
  | nil => simpa using WordAlgorithmRelease.erase input
  | cons j js ih =>
    apply (eqWord input read (number input (tag j)) (ops j) ih).output
    intro x
    by_cases e : idx x = j
    · simp [e]
    simp [inj.eq_iff,e]

theorem finite_select [Fintype J] (input : Fits r u) (inj : Function.Injective tag)
    (read : Computes r u (digits fun x => tag (idx x))) (ops : ∀ j, Computes r u (v j)) :
    Computes r u (fun x => v (idx x) x) := by
  classical
  simpa using dispatch input inj read ops Finset.univ.toList

end OwfCommit.WordAlgorithmVector
