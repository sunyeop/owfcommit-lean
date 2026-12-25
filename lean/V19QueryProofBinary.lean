import V19RoundProofInput
import V19RankProofTable
import V19RankProofWidth

/-! Re-encode bounded counters in the exact self-delimiting binary form
used by the verifier, including a zero-width payload for zero. -/
namespace OwfCommit.V19QueryProofBinary

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit)
open V19NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open V19AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19NPRowCodec.natBits from V19NPRowCodec

def digit (k n : ℕ) := decide (2^k ≤ n % (2^k*2))

theorem binary {w n : ℕ} (ok : n < 2^w) :
    OwfCommit.V19NPRowCodec.natBits w n =
      List.ofFn (fun i : Fin w => digit (w - (i.val+1)) n) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [OwfCommit.V19NPRowCodec.natBits,List.ofFn_succ]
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
  have W : Computes r u (fun x => V19RankProofWidth.power (k x)) :=
    cat input (literal input [true]) (uniformBits input K false)
  exact numEq (V19RoundProofBinary.decode input W
    (small.mono (fun _ => (V19RankProofWidth.value_power _).le)))
    (fun _ => V19RankProofWidth.value_power _)

theorem repr (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => V19RoundProofBinary.repr (n x)) := by
  let w := fun x => Nat.clog 2 (n x+1)
  let k := fun i : Range w => w i.1 - (i.2.val+1)
  have W := logTwo input (plus input N (number input 1))
  have h := room input W
  have J := V19CircuitProofTable.index input W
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
  have test := V19RoutineProofPredicate.not h (natLt h R P)
  have bit : Given r u w (fun x i => [digit (w x - (i.val+1)) (n x)]) := by
    apply test.output
    intro i
    simp only [digit,k,not_lt]
  apply (bits (g := fun x i => digit (w x - (i.val+1)) (n x)) input W bit).output
  intro x
  exact (binary ((Nat.lt_succ_self (n x)).trans_le (Nat.le_pow_clog Nat.one_lt_two _))).symm

theorem numberField (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => encodeNat (n x)) :=
  (wrap input (repr input N)).output (fun _ => (V19RoundProofBinary.encoded _).symm)

open private OwfCommit.V19NPRowCodec.exchanges from V19NPRowCodec

theorem exchanges (t : Transcript) :
    V19RoutineProofTrace.body t = OwfCommit.V19NPRowCodec.exchanges t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rcases e with ⟨m,v⟩
    rw [OwfCommit.V19NPRowCodec.exchanges,V19RoutineProofTrace.body_cons,ih,List.append_assoc]

theorem transcript {t : X → Transcript} (input : Fits r u)
    (T : V19RoutineProofHistory.History r u t) :
    Computes r u (fun x => encodeTranscript (t x)) :=
  cat input (numberField input (V19RoutineProofHistory.sizeOfTrace input T))
    ((V19RoutineProofHistory.content input T).output (fun _ => exchanges _))

theorem count (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => entries (n x)) :=
  numEq (V19RoutineProofSum.floor input (times input N (minus input N (number input 1)))
    (number input 2)) (fun _ => V19NPRowCodec.edgeCount_eq _)

theorem vector_eq {α : Type} (enc : α → Word) {m : ℕ} (v : Fin m → α) :
    GraphWire.encodeVector enc v = (List.finRange m).flatMap (fun i => enc (v i)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    exact congrArg (enc (v 0) ++ ·) (ih (Fin.tail v))

end OwfCommit.V19QueryProofBinary
