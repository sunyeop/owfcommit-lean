import V19RoutineProofSum
import V19HashProofValid

/-! Uniform bit operations, parity, affine shares and Boolean inner products. -/
namespace OwfCommit.V19HonestProofBits

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n j : X → ℕ} {u v w : X → Word} {a b : X → Bool}

theorem len (input : Fits r u) (V : Computes r u v) :
    Computes r u (digits fun x => (v x).length) :=
  V.seq (V19RoutineProofLength.length (fits_of_computes V input))

theorem width {y : ∀ x, Bits (n x)} (input : Fits r u) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (digits n) :=
  numEq (len input Y) (fun _ => List.length_ofFn)

theorem unpack (input : Fits r u) (V : Computes r u v) {j : ∀ x, Fin (v x).length}
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => [(v x).get (j x)]) := by
  apply (take input (drop input V J) (number input 1)).output
  intro x
  simpa only [List.ofFn_get] using at_index (v x).get (j x)

theorem boolOf (input : Fits r u) (A : Computes r u (digits fun x => (a x).toNat)) :
    Computes r u (fun x => [a x]) := by
  apply (selectWord input A (literal input [true]) (literal input [false])).output
  intro x
  cases a x <;> rfl

theorem both (input : Fits r u) (A : Computes r u (fun x => [a x]))
    (B : Computes r u (fun x => [b x])) : Computes r u (fun x => [a x && b x]) := by
  apply (byBit input A B (literal input [false])).output
  intro x
  cases a x <;> rfl

theorem neg (input : Fits r u) (A : Computes r u (fun x => [a x])) :
    Computes r u (fun x => [!(a x)]) := by
  apply (byBit input A (literal input [false]) (literal input [true])).output
  intro x
  cases a x <;> rfl

theorem parity_num {m : ℕ} (v : Bits m) :
    (∑ i, (v i).toNat)%2 = (parity (List.ofFn v)).toNat := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ]
    change ((v 0).toNat + ∑ i, (Fin.tail v i).toNat)%2 =
      ((v 0).xor (parity (List.ofFn (Fin.tail v)))).toNat
    rw [Nat.add_mod,ih]
    cases v 0 <;> cases parity (List.ofFn (Fin.tail v)) <;> rfl

theorem parityBits {y : ∀ x, Bits (n x)} (input : Fits r u)
    (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => [parity (List.ofFn (y x))]) := by
  have N := width input Y
  let p := fun i : Range n => i.1
  have h := room input N
  have J := V19CircuitProofTable.index input N
  have A := readBit (v := fun i => y (p i)) (i := fun i => i.2) h
      ((V19RoutineProofPair.tail h).seq (Y.restrict p)) J
  have count := V19RoutineProofSum.sum input N (f := fun x i => (y x i).toNat) (toCount A)
  exact boolOf input (numEq (modulo input count (number input 2)) (fun x => parity_num _))

theorem shares {y : ∀ x, Bits (n x)} (input : Fits r u)
    (A : Computes r u (fun x => [a x])) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Computes r u (fun x => List.ofFn (honestShares (a x) (y x))) := by
  apply (cat input (V19RoutineProofBit.xor input A (parityBits input Y)) Y).output
  intro x
  rw [List.ofFn_succ]
  simp [honestShares]

theorem innerParity {m : ℕ} (s v : Bits m) :
    innerProduct s v = parity (List.ofFn fun i => s i && v i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [innerProduct,ih,List.ofFn_succ]
    rfl

theorem dot {y z : ∀ x, Bits (n x)} (input : Fits r u)
    (Y : Computes r u (fun x => List.ofFn (y x))) (Z : Computes r u (fun x => List.ofFn (z x))) :
    Computes r u (fun x => [innerProduct (y x) (z x)]) := by
  have N := width input Y
  let p := fun i : Range n => i.1
  have h := room input N
  have J := V19CircuitProofTable.index input N
  have original := V19RoutineProofPair.tail h
  have left := readBit (v := fun i => y (p i)) (i := fun i => i.2) h (original.seq (Y.restrict p)) J
  have right := readBit (v := fun i => z (p i)) (i := fun i => i.2) h (original.seq (Z.restrict p)) J
  have bits := V19RoutineProofTable.bits input N (g := fun x i => y x i && z x i) (both h left right)
  apply (parityBits input bits).output
  intro x
  rw [innerParity]

end OwfCommit.V19HonestProofBits
