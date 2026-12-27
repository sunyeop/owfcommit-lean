import OwfCommit.Protocol.HonestImplementation.Job
import OwfCommit.Machines.WordAlgorithms.Data
import OwfCommit.Arguments.Permutations.PermutationRankArithmetic

/-! Long division with a unary remainder and a fixed-length binary quotient for the permutation decoder. -/
namespace OwfCommit.PermutationIndexDivide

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
open WordAlgorithmFrame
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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def accumulate (n : ℕ) (b : Bool) := 2*n+b.toNat

def value (w : Word) := w.foldl accumulate 0

theorem value_empty : value [] = 0 := rfl

theorem value_snoc (w : Word) (b : Bool) :
    value (w ++ [b]) = 2*value w + b.toNat := by
  rw [value,List.foldl_append]
  rfl

theorem value_append (v w : Word) : value (v ++ w) = 2^w.length * value v + value w := by
  induction w using List.reverseRecOn with
  | nil => simp [value_empty]
  | append_singleton w b ih =>
    rw [← List.append_assoc,value_snoc,ih,value_snoc,List.length_append]
    simp only [List.length_singleton,pow_succ]
    ring

open private OwfCommit.PermutationTapeMachine.binary_succ from OwfCommit.Arguments.Permutations.PermutationTapeMachine

theorem value_vector {n : ℕ} (w : Bits n) : value (List.ofFn w) = (binary n w).val := by
  induction n with
  | zero =>
    have h := (binary 0 w).isLt
    rw [List.ofFn_zero,value_empty]
    omega
  | succ n ih =>
    rw [List.ofFn_succ,← List.singleton_append,value_append,List.length_ofFn,ih,
      OwfCommit.PermutationTapeMachine.binary_succ]
    cases w 0 <;> simp [value,accumulate,Nat.add_comm] <;> rfl

def step (d : ℕ) (st : ℕ × Word) (b : Bool) : ℕ × Word :=
  let a := 2*st.1+b.toNat
  if a < d then (a,st.2++[false]) else (a-d,st.2++[true])

def divide (d : ℕ) (w : Word) := w.foldl (step d) (0,[])

theorem snoc (d : ℕ) (w : Word) (b : Bool) :
    divide d (w++[b]) = step d (divide d w) b := by
  rw [divide,List.foldl_append]
  rfl

theorem invariant {d : ℕ} (pos : 0 < d) (w : Word) :
    (divide d w).1 < d ∧ (divide d w).2.length = w.length ∧
      (divide d w).1 + d*value (divide d w).2 = value w := by
  induction w using List.reverseRecOn with
  | nil => simp [divide,value_empty,pos]
  | append_singleton w b ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    rw [snoc,value_snoc,step]
    split <;> simp only [List.length_append,List.length_singleton,value_snoc,Bool.toNat_false,
      Bool.toNat_true,Nat.mul_add,Nat.mul_zero,Nat.mul_one,
      show d * (2 * value (divide d w).2) = 2*(d*value (divide d w).2) by ring] <;> omega

theorem quotient {d : ℕ} (pos : 0 < d) (w : Word) :
    value (divide d w).2 = value w / d ∧ (divide d w).1 = value w % d := by
  have I := invariant pos w
  have H := (Nat.div_mod_unique pos).mpr ⟨I.2.2,I.1⟩
  exact ⟨H.1.symm,H.2.symm⟩

end OwfCommit.PermutationIndexDivide
