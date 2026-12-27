import OwfCommit.Arguments.PermutationIndex.Long

/-! Compare any binary rank with a factorial using only divisions by the successive small integers. -/
namespace OwfCommit.PermutationIndexReduce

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def shrink (w : Word) : ℕ → Word
  | 0 => w
  | h+1 => (divide (h+1) (shrink w h)).2

theorem length (w : Word) (h : ℕ) : (shrink w h).length = w.length := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [shrink,(invariant (Nat.succ_pos h) _).2.1,ih]

theorem correct (w : Word) (h : ℕ) : value (shrink w h) = value w / h.factorial := by
  induction h with
  | zero => simp [shrink]
  | succ h ih =>
    rw [shrink,(quotient (Nat.succ_pos h) _).1,ih,Nat.div_div_eq_div_mul,
      Nat.mul_comm h.factorial,← Nat.factorial_succ]

theorem zero_iff (w : Word) : value w = 0 ↔ w = List.replicate w.length false := by
  induction w using List.reverseRecOn with
  | nil => simp [value_empty]
  | append_singleton w b ih =>
    rw [value_snoc,List.length_append,List.length_singleton,List.replicate_add]
    cases b <;> simp [ih]

theorem fits_iff (w : Word) (h : ℕ) :
    shrink w h = List.replicate w.length false ↔ value w < h.factorial := by
  rw [← length w h,← zero_iff,correct,Nat.div_eq_zero_iff_lt (Nat.factorial_pos _)]

variable {X : Type} {r n : X → ℕ} {u w : X → Word}

theorem reduce (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Computes r u (fun x => shrink (w x) (n x)) := by
  let f := fun x j => shrink (w x) j
  have bd : Fits (source n r) (WordAlgorithmFold.state n f) := by
    apply ((fits_of_computes W input).restrict (fun i : Range n => i.1)).mono
    exact fun _ => (length ..).le
  apply WordAlgorithmFold.fold (f := f) input N W bd
  intro h _ J T
  exact (PermutationIndexLong.compiled h T (plus h J (number h 1)) (fun _ => Nat.succ_pos _)).2

theorem test (input : Fits r u) (W : Computes r u w) (N : Computes r u (digits n)) :
    Checks r u (fun x => value (w x) < (n x).factorial) :=
  transfer (words input (reduce input W N) (uniformBits input (len input W) false))
    (fun _ => fits_iff ..)

end OwfCommit.PermutationIndexReduce
