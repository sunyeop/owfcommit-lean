import OwfCommit.Arguments.PermutationIndex.Greedy

/-! A bottom-up permutation table agrees with the recursive rank equivalence, even on ranks reduced modulo the permutation count. -/
namespace OwfCommit.PermutationIndexTable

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

def tableOf {h : ℕ} (σ : Relabeling h) := List.ofFn (fun i => (σ i).val)

def perm (w : Word) (h : ℕ) : Relabeling h :=
  unrank h ⟨value w % h.factorial,Nat.mod_lt _ (Nat.factorial_pos _)⟩

def digit (w : Word) (h : ℕ) := (divide (h+1) (shrink w h)).1

def bump (d j : ℕ) := if j+1 = d then 0 else j+1

theorem digit_eq (w : Word) (h : ℕ) : digit w h = value w / h.factorial % (h+1) := by
  rw [digit,(quotient (Nat.succ_pos h) _).2,PermutationIndexReduce.correct]

theorem extendPerm (w : Word) (h : ℕ) :
    perm w (h+1) = Equiv.Perm.decomposeFin.symm
      (⟨digit w h,(invariant (Nat.succ_pos h) _).1⟩,perm w h) := by
  rw [perm,unrank]
  apply congrArg Equiv.Perm.decomposeFin.symm
  apply Prod.ext
  · apply Fin.ext
    change value w % (h+1).factorial / h.factorial = digit w h
    rw [Nat.factorial_succ,Nat.mod_mul_left_div_self,digit_eq]
  · apply congrArg (unrank h)
    apply Fin.ext
    change value w % (h+1).factorial % h.factorial = value w%h.factorial
    rw [Nat.factorial_succ,Nat.mod_mul_left_mod]

theorem next (w : Word) (h : ℕ) :
    tableOf (perm w (h+1)) = digit w h :: (tableOf (perm w h)).map (bump (digit w h)) := by
  rw [extendPerm,tableOf,List.ofFn_succ,Equiv.Perm.decomposeFin_symm_apply_zero,
    tableOf,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_apply_def,ite_eq_right (Fin.succ_ne_zero _)]
  simp only [Function.comp_apply,bump,Fin.ext_iff,Fin.val_succ]
  split <;> rfl

theorem bound {h : ℕ} (σ : Relabeling h) :
    (serial ones (tableOf σ)).length ≤ h*(2*h+2)+1 := by
  rw [serial_size,tableOf,total_ofFn]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i : Fin h, (2*h+2) := Finset.sum_le_sum (fun i _ => by
      simp only [WordAlgorithmSequence.cost,ones,List.length_replicate]
      have := (σ i).isLt
      omega)
    _ = _ := by simp

end OwfCommit.PermutationIndexTable
