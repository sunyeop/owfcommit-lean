import OwfCommit.Simulation.RoundInput.Input
import OwfCommit.Arguments.PermutationIndex.Table
import OwfCommit.Arguments.PermutationIndex.Width

/-! Re-encode bounded counters in the exact self-delimiting binary form
used by the verifier, including a zero-width payload for zero. -/
namespace OwfCommit.VerifierQueryBinary

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit)
open NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NPRowCodec.natBits from OwfCommit.Arguments.Provers.RowCodec

def digit (k n : ℕ) := decide (2^k ≤ n % (2^k*2))

theorem binary {w n : ℕ} (ok : n < 2^w) :
    OwfCommit.NPRowCodec.natBits w n =
      List.ofFn (fun i : Fin w => digit (w - (i.val+1)) n) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [OwfCommit.NPRowCodec.natBits,List.ofFn_succ]
    congr 1
    · rw [Fin.val_zero,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,digit,← pow_succ,
        Nat.mod_eq_of_lt ok]
    · rw [ih (Nat.mod_lt _ (by positivity))]
      apply congrArg List.ofFn
      funext i
      have le : w - (i.val+1) + 1 ≤ w := by omega
      simp only [Fin.val_succ,Nat.succ_sub_succ_eq_sub,digit,← pow_succ,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)]

variable {X : Type} {r n k : X → ℕ} {u : X → Word}

theorem power (input : Fits r u) (K : Computes r u (digits k))
    (small : Poly r (fun x => 2^k x)) : Computes r u (digits fun x => 2^k x) := by
  have W : Computes r u (fun x => PermutationIndexWidth.power (k x)) :=
    cat input (literal input [true]) (uniformBits input K false)
  exact numEq (RoundInputCodeBinary.decode input W
    (small.mono (fun _ => (PermutationIndexWidth.value_power _).le)))
    (fun _ => PermutationIndexWidth.value_power _)

theorem repr (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => RoundInputCodeBinary.repr (n x)) := by
  let w := fun x => Nat.clog 2 (n x+1)
  let k := fun i : Range w => w i.1 - (i.2.val+1)
  have W := logTwo input (plus input N (number input 1))
  have h := room input W
  have J := GateArithmeticTable.index input W
  have K : Computes (source w r) (extended w u) (digits k) :=
    minus h (lift input W W) (plus h J (number h 1))
  have S := lift input W N
  have B : Poly (source w r) (fun i => 2^k i) := by
    apply (size h S).mono
    intro i
    have le : k i < w i.1 := Nat.sub_lt (Nat.zero_lt_of_lt i.2.isLt) (Nat.succ_pos _)
    exact Nat.le_of_lt_succ ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp le)
  have P := power h K B
  have R := modulo h S (times h P (number h 2))
  have test := WordAlgorithmPredicate.not h (natLt h R P)
  have bit : Given r u w (fun x i => [digit (w x - (i.val+1)) (n x)]) := by
    apply test.output
    intro i
    simp only [digit,k,not_lt]
  apply (bits (g := fun x i => digit (w x - (i.val+1)) (n x)) input W bit).output
  intro x
  exact (binary ((Nat.lt_succ_self (n x)).trans_le (Nat.le_pow_clog Nat.one_lt_two _))).symm

theorem numberField (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => encodeNat (n x)) :=
  (wrap input (repr input N)).output (fun _ => (RoundInputCodeBinary.encoded _).symm)

open private OwfCommit.NPRowCodec.exchanges from OwfCommit.Arguments.Provers.RowCodec

theorem exchanges (t : Transcript) :
    WordAlgorithmTrace.body t = OwfCommit.NPRowCodec.exchanges t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨m,v⟩
    rw [OwfCommit.NPRowCodec.exchanges,WordAlgorithmTrace.body_cons,ih,List.append_assoc]

theorem transcript {t : X → Transcript} (input : Fits r u)
    (T : WordAlgorithmHistory.History r u t) :
    Computes r u (fun x => encodeTranscript (t x)) :=
  cat input (numberField input (WordAlgorithmHistory.sizeOfTrace input T))
    ((WordAlgorithmHistory.content input T).output (fun _ => exchanges _))

theorem count (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => entries (n x)) :=
  numEq (WordAlgorithmSum.floor input (times input N (minus input N (number input 1)))
    (number input 2)) (fun _ => NPRowCodec.edgeCount_eq _)

theorem vector_eq {α : Type} (enc : α → Word) {m : ℕ} (v : Fin m → α) :
    GraphWire.encodeVector enc v = (List.finRange m).flatMap (fun i => enc (v i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    exact congrArg (enc (v 0) ++ ·) (ih (Fin.tail v))

end OwfCommit.VerifierQueryBinary
