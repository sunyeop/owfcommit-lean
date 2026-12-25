import V19NPVerifier
import V19RoutineProofPredicate

/-! Evaluate initial certificate bits and the parallel update of every wire
from a single description of the verification circuit. -/
namespace OwfCommit.V19NP.AssignUniform

open V19Sat (Assignment)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofJoin (digits number plus size)
open V19RoutineProofLoop (Range)
open V19RoutineProofTable (bits)
open V19CircuitProofTable (room source extended index)
open V19RoutineProofBit (readBit byBit)
open V19RoutineProofPredicate (natEq natLt iteWord)
open V19RoutineProofSlice (joinWords joinBound join)
open V19HonestProofBits (len both neg)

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
  have D := V19RoutineProofSlice.drop input hw J
  have T := V19RoutineProofSlice.take input D (number input 1)
  apply (iteWord input (natLt input J W) T (natEq input J W)).output
  intro y
  by_cases hj : j y < (w y).length
  · simp only [ite_eq_left hj, List.getElem?_eq_getElem hj, Option.getD_some]
    simpa only [List.ofFn_get, List.get_eq_getElem] using V19RoutineProofBit.at_index (w y).get ⟨j y,hj⟩
  · simp only [ite_eq_right hj, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    exact congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by simp))

theorem initial (h : Uniform v C) (input : Fits r u) (hx : Computes r u x)
    (hw : Computes r u w) :
    Computes r u (fun y => List.ofFn (seed (v (x y)) (w y))) := by
  have N := count h input hx
  apply bits input N (g := fun y => seed (v (x y)) (w y))
  have A := room input N
  have W := (V19RoutineProofPair.tail A).seq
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
  have T := V19RoutineProofPair.tail A
  exact gate h (x := fun j => x (p j)) (a := fun j => a (p j)) A
    (T.seq (hx.restrict p)) (T.seq (ha.restrict p)) (fun j => j.2) (index input N)

end OwfCommit.V19NP.AssignUniform
