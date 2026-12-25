import V19RankProofWidth

/-! Compute the largest accepted binary rank by extending a prefix, without a unary factorial. -/
namespace OwfCommit.V19RankProofGreedy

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

def trial (w : Word) (k : ℕ) := w ++ true :: List.replicate k false

def extend (h k : ℕ) (w : Word) :=
  if value (trial w k) < h.factorial then w ++ [true] else w ++ [false]

def grow (h m : ℕ) : ℕ → Word
  | 0 => []
  | j+1 => extend h (m-(j+1)) (grow h m j)

theorem length (h m j : ℕ) : (grow h m j).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [grow,extend]; split <;> simp [ih]

theorem trial_value (w : Word) (k : ℕ) : value (trial w k) = (2*value w+1)*2^k := by
  have zero := (V19RankProofReduce.zero_iff (List.replicate k false)).mpr (by simp)
  rw [trial,← List.singleton_append,← List.append_assoc,value_append,value_snoc,
    zero,List.length_replicate,Nat.add_zero,Nat.mul_comm]
  rfl

theorem bounds (h m : ℕ) (fits : h.factorial ≤ 2^m) (j : ℕ) (le : j ≤ m) :
    value (grow h m j)*2^(m-j) < h.factorial ∧
    h.factorial ≤ (value (grow h m j)+1)*2^(m-j) := by
  induction j with
  | zero => simpa [grow,value_empty] using And.intro (Nat.factorial_pos h) fits
  | succ j ih =>
    have a := ih (by omega)
    rw [show m-j = m-(j+1)+1 by omega,pow_succ] at a
    rw [grow,extend,trial_value]
    split
    · rename_i ok
      rw [value_snoc,Bool.toNat_true]
      refine ⟨ok,a.2.trans_eq ?_⟩
      ring
    · rename_i ok
      rw [value_snoc,Bool.toNat_false,Nat.add_zero]
      refine ⟨?_,Nat.le_of_not_lt ok⟩
      apply lt_of_eq_of_lt _ a.1
      ring

theorem vector {n : ℕ} (w : Word) (v : Bits n) (le : w.length = n)
    (eq : value w = (binary n v).val) : w = List.ofFn v := by
  subst n
  have E := value_vector w.get
  rw [List.ofFn_get,eq] at E
  have h := (binary w.length).injective (Fin.ext E)
  rw [h,List.ofFn_get]

theorem correct (h : ℕ) :
    grow h (PermutationTapeMachine.width h) (PermutationTapeMachine.width h) =
      List.ofFn (PermutationTapeMachine.limit h) := by
  apply vector _ _ (length ..)
  have b := bounds h (PermutationTapeMachine.width h) (Nat.le_pow_clog Nat.one_lt_two _)
    _ le_rfl
  rw [PermutationTapeMachine.limit,Equiv.apply_symm_apply]
  simp only [Nat.sub_self,pow_zero,Nat.mul_one] at b
  change _ = h.factorial-1
  omega

variable {X : Type} {r n m : X → ℕ} {u : X → Word}

theorem generate (input : Fits r u) (N : Computes r u (digits n))
    (M : Computes r u (digits m)) : Computes r u (fun x => grow (n x) (m x) (m x)) := by
  let f := fun x j => grow (n x) (m x) j
  have bd : Fits (source m r) (V19RoutineProofFold.state m f) := by
    apply (V19RoutineProofTable.within (size input M)).mono
    exact fun _ => (length ..).le
  apply V19RoutineProofFold.fold (f := f) input M (literal input []) bd
  intro h U J prev
  have K := minus h (U.seq (M.restrict (fun i : Range m => i.1))) (plus h J (number h 1))
  have V := cat h prev (cat h (literal h [true]) (uniformBits h K false))
  have P := V19RankProofReduce.test h V (U.seq (N.restrict (fun i : Range m => i.1)))
  exact iteWord h P (cat h prev (literal h [true])) (cat h prev (literal h [false]))

theorem limit (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => List.ofFn (PermutationTapeMachine.limit (n x))) :=
  (generate input N (V19RankProofWidth.measure input N)).output (fun _ => correct _)

end OwfCommit.V19RankProofGreedy
