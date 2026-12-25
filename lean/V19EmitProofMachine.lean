import V19EmitProofThreshold
import V19RoutineProofPredicate

/-! One finite stack routine for each decision used by the coherent
probes. The parameters and histories are ordinary input fields. -/
namespace OwfCommit.V19EmitProofMachine

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit V19HonestProofBits V19RoutineProofPredicate
open V19CircuitProofTable (room source extended)
open V19RoutineProofSum (numEq)
open V19EmitProofMoments V19EmitProofCoin V19EmitProofDecision V19EmitProofThreshold
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n m i a b : X → ℕ} {u : X → Word} {h : ∀ x, Bits (n x)}

theorem count_eq {k : ℕ} (v : Bits k) : (∑ j, (!v j).toNat) = zeros v := by
  induction k with
  | zero => simp [zeros]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    change (!v 0).toNat + (∑ j, (!(Fin.tail v j)).toNat) = zeros v
    rw [ih,zeros,zeros,List.ofFn_succ]
    cases v 0 <;> simp [Nat.add_comm] <;> rfl

theorem count (input : Fits r u) (H : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (digits fun x => zeros (h x)) := by
  have N := width input H
  let p := fun i : Range n => i.1
  have ctx := room input N
  have J := V19CircuitProofTable.index input N
  have W := readBit (v := fun i => h (p i)) (i := fun i => i.2) ctx
    ((V19RoutineProofPair.tail ctx).seq (H.restrict p)) J
  have T := V19RoutineProofSum.sum input N (f := fun x j => (!(h x j)).toNat)
    (toCount (neg ctx W))
  exact numEq T (fun x => count_eq (h x))

theorem le (input : Fits r u) (A : Computes r u (digits a)) (B : Computes r u (digits b)) :
    Checks r u (fun x => a x ≤ b x) :=
  transfer (V19RoutineProofPredicate.not input (natLt input B A)) fun _ => Nat.not_lt

/-- The returned bit is the sign to phase on a negative majority. -/
theorem rewind (input : Fits r u) (H : Computes r u (fun x => List.ofFn (h x))) :
    Checks r u (fun x => 2 * zeros (h x) < n x) :=
  natLt input (times input (number input 2) (count input H)) (width input H)

theorem phase_eq {t : ℕ} (v : Bits t) :
    phase (decide (2*zeros v < t)) = majority v := by
  unfold phase majority
  by_cases h : 2 * zeros v < t
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.not_lt.mp h]

theorem square (input : Fits r u) (A : Computes r u (digits a)) :
    Computes r u (digits fun x => a x ^ 2) :=
  numEq (times input A A) fun _ => (pow_two _).symm

theorem mark (input : Fits r u) (D : Computes r u (digits a))
    (S : Computes r u (digits b)) (H : Computes r u (fun x => List.ofFn (h x)))
    (M : Computes r u (digits m)) (I : Computes r u (digits i)) :
    Computes r u (fun x => [accept (a x) (b x) (n x) (zeros (h x)) (m x) (i x+1)]) := by
  have K := plus input I (number input 1)
  have N := width input H
  have A := times input K D
  have B := times input M S
  have left := times input (times input (square input K) D)
    (plus input (times input (minus input D S) N)
      (times input (times input (number input 2) S) (count input H)))
  have right := times input (square input (minus input B A)) N
  exact both input (le input A B) (le input left right)

theorem record {c : X → Coin} (input : Fits r u)
    (D : Computes r u (digits fun x => (c x).total))
    (F : Computes r u (digits fun x => (c x).flips))
    (H : Computes r u (fun x => List.ofFn (h x))) (hn : ∀ x, 0 < n x)
    (M : Computes r u (digits m)) (I : Computes r u (digits i)) :
    Checks r u (fun x => i x < level (1-2*(c x).η) (m x) (h x)) := by
  have S := minus input D (times input (number input 2) F)
  apply (mark input D S H M I).output
  intro x
  apply congrArg (fun t => [t])
  exact Bool.eq_iff_iff.mpr ((coin_test (c x) (hn x) (m x) (i x) (h x)).trans
    decide_eq_true_iff.symm)

end OwfCommit.V19EmitProofMachine
