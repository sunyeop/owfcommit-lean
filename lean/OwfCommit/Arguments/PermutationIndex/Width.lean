import OwfCommit.Arguments.PermutationIndex.Reduce

/-! Compute the exact rank tape length, including the zero-bit boundary at zero and one vertices. -/
namespace OwfCommit.PermutationIndexWidth

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open WordAlgorithmSequence (Data serial total serial_size total_ofFn)
open HonestImplementationJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open PermutationIndexDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
open PermutationIndexReduce (shrink)
open HonestImplementationCases (Bit)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def power (i : ℕ) : Word := true :: List.replicate i false

theorem value_power (i : ℕ) : value (power i) = 2^i := by
  have z := (PermutationIndexReduce.zero_iff (List.replicate i false)).mpr (by simp)
  rw [power,← List.singleton_append,value_append,List.length_replicate,z]
  simp [value,accumulate]

theorem count (h m : ℕ) :
    (∑ i : Fin m, if value (power i.val) < h.factorial then 1 else 0 : ℕ) =
      min m (PermutationTapeMachine.width h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin m, if value (power i.val) < h.factorial then 1 else 0 : ℕ) +
      (if value (power m) < h.factorial then 1 else 0) = _
    rw [ih,value_power]
    simp only [← Nat.lt_clog_iff_pow_lt Nat.one_lt_two]
    unfold PermutationTapeMachine.width
    split <;> omega

theorem length_le (h : ℕ) : PermutationTapeMachine.width h ≤ h*h := by
  simpa only [one_mul,pow_two] using PermutationDecoder.bits_bound h 1

variable {X : Type} {r n : X → ℕ} {u : X → Word}

theorem measure (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => PermutationTapeMachine.width (n x)) := by
  let m := fun x => n x*n x
  have M := times input N N
  have h := room input M
  have J := GateArithmeticTable.index input M
  have V := cat h (literal h [true]) (uniformBits h J false)
  have P := PermutationIndexReduce.test h V (lift input M N)
  have A : Computes (source m r) (extended m u)
      (digits fun i => if value (power i.2.val) < (n i.1).factorial then 1 else 0) := by
    apply (iteWord h P (number h 1) (number h 0)).output
    intro i
    by_cases e : value (power i.2.val) < (n i.1).factorial <;>
      simp only [digits,power] at e ⊢ <;> simp [e]
  have S := WordAlgorithmSum.sum (f := fun x i =>
    if value (power i.val) < (n x).factorial then 1 else 0) input M A
  exact numEq S (fun x => (count ..).trans (Nat.min_eq_right (length_le _)))

end OwfCommit.PermutationIndexWidth
