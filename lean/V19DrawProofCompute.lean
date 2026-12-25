import V19DrawProofSelect

/-! Read each component of a round's fair register by uniform polynomial
time routines. The numeric inputs specify public sizes only. -/
namespace OwfCommit.V19DrawProofCompute

open HamiltonianProtocol MatrixGuess
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit)
open V19RankProofTable (tableOf)
open V19DrawProofBits

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {X : Type} {r n h : X → ℕ} {u : X → Word}

/-- The lexicographic edge order has length `h*(h-1)/2`. -/
theorem compute_entries (input : Fits r u) (H : Computes r u (digits h)) :
    Computes r u (digits fun i => entries (h i)) := by
  have one := number input 1
  have prod := times input H (minus input H one)
  apply V19RoutineProofSum.numEq (half input (minus input prod one))
  intro i
  rw [entries,ProtocolCost.edgeOrder_length,ProtocolCost.card_edges,Nat.choose_two_right]
  omega

theorem compute_ranks (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h)) :
    Computes r u (digits fun i => ranks (n i) (h i)) :=
  times input N (V19RankProofWidth.measure input H)

variable (P : BitProtocol) {x : ∀ i, Bits (width P (n i) (h i))}

theorem compute_width (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (S : Computes r u (digits fun i => P.senderCoins (n i))) :
    Computes r u (digits fun i => width P (n i) (h i)) :=
  plus input (plus input (compute_ranks input N H) (times input (compute_entries input H) S))
    (number input 1)

theorem split (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (D : Computes r u (fun i => List.ofFn (x i))) :
    Bit r u (fun i => guess (x i)) ∧
    Computes r u (fun i => List.ofFn (rankWord P (n i) (h i) (x i))) ∧
    Computes r u (fun i => List.ofFn (edgeWord P (n i) (h i) (x i))) := by
  have L := compute_ranks input N H
  have B : Bit r u (fun i => guess (x i)) :=
    readBit (v := x) (i := fun _ => 0) input D (number input 0)
  have rest := drop input D (number input 1)
  refine ⟨B,(take input rest L).output ?_,(drop input rest L).output ?_⟩
  · intro i
    rw [parts P (n i) (h i)]
    exact List.take_left' List.length_ofFn
  · intro i
    rw [parts P (n i) (h i)]
    exact List.drop_left' List.length_ofFn

theorem read_tapes (input : Fits r u) (H : Computes r u (digits h))
    (S : Computes r u (digits fun i => P.senderCoins (n i)))
    (E : Computes r u (fun i => List.ofFn (edgeWord P (n i) (h i) (x i)))) :
    Given r u (fun i => entries (h i))
      (fun i j => List.ofFn (tapes P (n i) (h i) (x i) ((edgeOrder _).get j))) := by
  let m := fun i => entries (h i)
  let p := fun j : Range m => j.1
  have M := compute_entries input H
  have a := room input M
  have D := (V19RoutineProofPair.tail a).seq (E.restrict p)
  have Q := V19HonestProofBlocks.block (m := fun j => m (p j))
    (k := fun j => P.senderCoins (n (p j))) (i := fun j => j.2)
    (z := fun j => edgeWord P (n (p j)) (h (p j)) (x (p j)))
    a D (lift input M S) (V19CircuitProofTable.index input M)
  exact Q.output (fun j => congrArg List.ofFn
    (funext fun k => (tapes_get P (n (p j)) (h (p j)) (x (p j)) j.2 k).symm))

/-- Obtain the guess bit, unary permutation table and indexed sender tapes
from a single accessible list of fair bits. -/
theorem extract (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (S : Computes r u (digits fun i => P.senderCoins (n i)))
    (D : Computes r u (fun i => List.ofFn (x i))) :
    Bit r u (fun i => guess (x i)) ∧
    Data r u (fun _ => ones) (fun i => tableOf (perm P (n i) (h i) (x i))) ∧
    Given r u (fun i => entries (h i))
      (fun i j => List.ofFn (tapes P (n i) (h i) (x i) ((edgeOrder _).get j))) := by
  obtain ⟨B,R,E⟩ := split P (x := x) input N H D
  exact ⟨B,V19DrawProofSelect.table (v := fun i => rankWord P (n i) (h i) (x i)) input N H R,
    read_tapes P (x := x) input H S E⟩

end OwfCommit.V19DrawProofCompute
