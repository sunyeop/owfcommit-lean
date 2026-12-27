import OwfCommit.Arguments.Reduction.NPVerifier
import OwfCommit.Machines.WordAlgorithms.Predicate

/-! Evaluate initial certificate bits and the parallel update of every wire
from a single description of the verification circuit. -/
namespace OwfCommit.CircuitNP.AssignUniform

open _root_.OwfCommit.Sat (Assignment)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (bits)
open GateArithmeticTable (room source extended index)
open WordAlgorithmBit (readBit byBit)
open WordAlgorithmPredicate (natEq natLt iteWord)
open WordAlgorithmSlice (joinWords joinBound join)
open HonestImplementationBits (len both neg)

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {v : Message → ℕ} {C : ∀ x, Circuit (v x)}
    {X : Type} {r : X → ℕ} {u : X → Word} {x w : X → Message}

theorem count (h : Uniform v C) (input : Fits r u) (hx : Computes r u x) :
    Computes r u (digits fun y => v (x y) + 1) :=
  plus input (hx.seq ((h.size.restrict x).raise (fits_of_computes hx input))) (number input 1)

theorem certificate {j : X → ℕ} (input : Fits r u) (hw : Computes r u w)
    (J : Computes r u (digits j)) :
    Computes r u (fun y => [(w y)[j y]?.getD (j y == (w y).length)]) := by
  have W := len input hw
  have D := WordAlgorithmSlice.drop input hw J
  have T := WordAlgorithmSlice.take input D (number input 1)
  apply (iteWord input (natLt input J W) T (natEq input J W)).output
  intro y
  by_cases hj : j y < (w y).length
  · simp only [ite_eq_left hj, List.getElem?_eq_getElem hj, Option.getD_some]
    simpa only [List.ofFn_get, List.get_eq_getElem] using WordAlgorithmBit.at_index (w y).get ⟨j y,hj⟩
  · simp only [ite_eq_right hj, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by simp))

theorem initial (h : Uniform v C) (input : Fits r u) (hx : Computes r u x)
    (hw : Computes r u w) :
    Computes r u (fun y => List.ofFn (seed (v (x y)) (w y))) := by
  have N := count h input hx
  apply bits input N (g := fun y => seed (v (x y)) (w y))
  have A := room input N
  have W := (WordAlgorithmPair.tail A).seq
    (hw.restrict (fun j : Range (fun y => v (x y)+1) => j.1))
  exact certificate A W (index input N)

variable {a : ∀ y, Assignment (v (x y))}

theorem gate (h : Uniform v C) (input : Fits r u) (hx : Computes r u x)
    (ha : Computes r u (fun y => List.ofFn (a y)))
    (i : ∀ y, Fin (v (x y)+1)) (I : Computes r u (digits fun y => (i y).val)) :
    Computes r u (fun y => [step (C (x y)) (a y) (i y)]) := by
  have W := hx.seq ((h.width.restrict x).raise (fits_of_computes hx input))
  obtain ⟨N,K,L,R⟩ := h.access x i input hx I
  have A := readBit (v := a) (i := i) input ha I
  have B := readBit (v := a) (i := fun y => (C (x y)).left (i y)) input ha L
  have D := readBit (v := a) (i := fun y => (C (x y)).right (i y)) input ha R
  have G := byBit input N (neg input (both input B D)) K
  apply (iteWord input (natLt input I W) A G).output
  intro y
  unfold step
  split_ifs <;> rfl

theorem update (h : Uniform v C) (input : Fits r u) (hx : Computes r u x)
    (ha : Computes r u (fun y => List.ofFn (a y))) :
    Computes r u (fun y => List.ofFn (step (C (x y)) (a y))) := by
  have N := count h input hx
  apply bits input N (g := fun y => step (C (x y)) (a y))
  let p := fun j : Range (fun y => v (x y)+1) => j.1
  have A := room input N
  have T := WordAlgorithmPair.tail A
  exact gate h (x := fun j => x (p j)) (a := fun j => a (p j)) A
    (T.seq (hx.restrict p)) (T.seq (ha.restrict p)) (fun j => j.2) (index input N)

end OwfCommit.CircuitNP.AssignUniform
