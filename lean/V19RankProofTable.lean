import V19RankProofGreedy

/-! A bottom-up permutation table agrees with the recursive rank equivalence, even on ranks reduced modulo the permutation count. -/
namespace OwfCommit.V19RankProofTable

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
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19RoutineProofSequence (Data serial total serial_size total_ofFn)
open V19HonestProofJob (unpack)
open PermutationDecoder (binary unrank)
open PermutationTapeMachine (Trial)
open HamiltonianProtocol (Relabeling)
open V19RankProofDivide (accumulate value value_empty value_snoc value_append value_vector
  divide quotient invariant snoc)
open V19RankProofReduce (shrink)
open V19HonestProofCases (Bit)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def tableOf {h : ℕ} (σ : Relabeling h) := List.ofFn (fun i => (σ i).val)

def perm (w : Word) (h : ℕ) : Relabeling h :=
  unrank h ⟨value w % h.factorial,Nat.mod_lt _ (Nat.factorial_pos _)⟩

def digit (w : Word) (h : ℕ) := (divide (h+1) (shrink w h)).1

def bump (d j : ℕ) := if j+1 = d then 0 else j+1

theorem digit_eq (w : Word) (h : ℕ) : digit w h = value w / h.factorial % (h+1) := by
  rw [digit,(quotient (Nat.succ_pos h) _).2,V19RankProofReduce.correct]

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
      simp only [V19RoutineProofSequence.cost,ones,List.length_replicate]
      have := (σ i).isLt
      omega)
    _ = _ := by simp

end OwfCommit.V19RankProofTable
