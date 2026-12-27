import OwfCommit.Machines.WordAlgorithms.Sum
import OwfCommit.Machines.ReversibleTransducerSemantics
import OwfCommit.Machines.WordAlgorithms.Vector

/-! A fixed number of variable-length word registers, with reusable reads, writes and branch tests. -/
namespace OwfCommit.WordAlgorithmArray

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmVector (eqWord finite_select)
open UniformWordMachine ReversibleTransducerSemantics
open GateArithmeticPacket (cat)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def array : (k : ℕ) → (Fin k → Word) → Word
  | 0, _ => []
  | k+1, f => joinWords (f 0) (array k (fun i => f i.succ))

variable {X : Type} {r : X → ℕ} {u v : X → Word} {k : ℕ}

theorem assemble (input : Fits r u) {f : X → Fin k → Word}
    (fields : ∀ i, Computes r u (fun x => f x i)) :
    Computes r u (fun x => array k (f x)) := by
  induction k with
  | zero => exact literal input []
  | succ k ih => exact join input (fields 0) (ih (f := fun x i => f x i.succ) fun i => fields i.succ)

theorem project {f : X → Fin k → Word} (input : Fits r (fun x => array k (f x))) (i : Fin k) :
    Computes r (fun x => array k (f x)) (fun x => f x i) := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have h : Fits r (fun x => joinWords (f x 0) (array k (fun i => f x i.succ))) := input
    obtain ⟨a,b⟩ := WordAlgorithmSlice.split h
    cases i using Fin.cases with
    | zero => exact a
    | succ i => exact b.seq (ih (f := fun x j => f x j.succ) (fits_of_computes b input) i)

theorem bounded {f : X → Fin k → Word} (h : ∀ i, Fits r (fun x => f x i)) :
    Fits r (fun x => array k (f x)) := by
  induction k with
  | zero => exact const r 0
  | succ k ih => exact joinBound (h 0) (ih (f := fun x i => f x i.succ) (fun i => h i.succ))

theorem update (input : Fits r u) {f : X → Fin k → Word}
    (fields : ∀ i, Computes r u (fun x => f x i)) (i : Fin k) (V : Computes r u v) :
    Computes r u (fun x => array k (Function.update (f x) i (v x))) := by
  apply assemble input
  intro j
  by_cases eq : j = i
  · simpa only [eq,Function.update_self] using V
  · simp only [Function.update_of_ne eq]
    exact fields j

def first (l : Word) := l.headD false

theorem front (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => [first (v x)]) := by
  apply (take input (cat input V (literal input [false])) (number input 1)).output
  intro x
  cases v x <;> rfl

theorem test {p q : X → Word} (input : Fits r u) (V : Computes r u v)
    (Y : Computes r u p) (N : Computes r u q) :
    Computes r u (fun x => if v x = [] then p x else q x) := by
  have L := V.seq (WordAlgorithmLength.length (fits_of_computes V input))
  apply (selectWord input L N Y).output
  intro x
  cases v x <;> simp

end OwfCommit.WordAlgorithmArray
