import OwfCommit.Arguments.PermutationIndex.Divide
import OwfCommit.Arguments.Verifiers.RoundInput

/-! Decode a binary field into a unary register when its value is polynomially bounded. The private memory dimension will remain binary. -/
namespace OwfCommit.RoundInputCodeBinary

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open PermutationIndexDivide (value value_append value_empty value_snoc)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat)
open GuessCircuitCost (Round)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NPRowCodec.natBits OwfCommit.NPRowCodec.natBits_length
  OwfCommit.NPRowCodec.unary from OwfCommit.Arguments.Provers.RowCodec

local notation "binary" => OwfCommit.NPRowCodec.natBits

def repr (n : ℕ) := binary (Nat.clog 2 (n+1)) n

theorem length (n : ℕ) : (repr n).length = Nat.clog 2 (n+1) :=
  OwfCommit.NPRowCodec.natBits_length ..

theorem encoded (n : ℕ) : encodeNat n = GraphWire.frame (repr n) := by
  simp [encodeNat,GraphWire.frame,repr,OwfCommit.NPRowCodec.unary,
    OwfCommit.NPRowCodec.natBits_length]

theorem little (w n : ℕ) (ok : n < 2^w) : value (binary w n) = n := by
  induction w generalizing n with
  | zero =>
    rw [OwfCommit.NPRowCodec.natBits,value_empty]
    omega
  | succ w ih =>
    rw [OwfCommit.NPRowCodec.natBits,← List.singleton_append,value_append,
      OwfCommit.NPRowCodec.natBits_length,ih _ (Nat.mod_lt _ (by positivity))]
    by_cases h : 2^w ≤ n
    · rw [pow_succ] at ok
      have sub := (Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (by omega))
      simp [h,sub,value,PermutationIndexDivide.accumulate]
    · simp [h,Nat.mod_eq_of_lt (by omega : n < 2^w),value,PermutationIndexDivide.accumulate]

theorem exact_value (n : ℕ) : value (repr n) = n :=
  little _ _ ((Nat.lt_succ_self n).trans_le (Nat.le_pow_clog Nat.one_lt_two _))

theorem monotone (w : Word) (j : ℕ) : value (w.take j) ≤ value w := by
  have h := value_append (w.take j) (w.drop j)
  rw [List.take_append_drop] at h
  rw [h]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right ..)

variable {X : Type} {r n : X → ℕ} {u w : X → Word}

theorem decode (input : Fits r u) (W : Computes r u w) (small : Poly r (fun x => value (w x))) :
    Computes r u (digits fun x => value (w x)) := by
  let m := fun x => (w x).length
  let p := fun i : Range m => i.1
  let f := fun x j => ones (value ((w x).take j))
  have bd : Fits (source m r) (WordAlgorithmFold.state m f) := by
    apply (small.restrict p).mono
    intro i
    change (ones (value ((w (p i)).take i.2.val))).length ≤ value (w (p i))
    simp only [ones,List.length_replicate]
    exact monotone ..
  have loop : Computes r u (fun x => f x (m x)) := by
    apply WordAlgorithmFold.fold (f := f) input (len input W) (literal input []) bd
    intro h A J U
    have B := HonestImplementationBits.unpack (j := fun i => i.2) h (A.seq (W.restrict p)) J
    have V : Computes _ _ (digits fun i : Range m => value ((w (p i)).take i.2.val)) := U
    apply (plus h (times h (number h 2) V) (toCount B)).output
    intro i
    dsimp only [digits,f,p]
    rw [List.take_succ_eq_append_getElem i.2.isLt,value_snoc]
    rfl
  exact loop.output (fun _ => by simp [f,m,digits])

theorem number_of_repr (input : Fits r u) (W : Computes r u (fun x => repr (n x))) (small : Poly r n) :
    Computes r u (digits n) := by
  have e : (fun x => value (repr (n x))) = n := funext (fun _ => exact_value _)
  exact numEq (decode input W (by rw [e]; exact small)) (fun _ => exact_value _)

end OwfCommit.RoundInputCodeBinary
