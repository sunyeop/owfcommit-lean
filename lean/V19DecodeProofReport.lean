import V19DecodeProofField
import V19RoutineProofTotal
import V19SharedOpening

/-! Read both fields of the observer, preserving the distinction between an empty message, a missing delimiter and a timeout. -/
namespace OwfCommit.V19DecodeProofReport

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
open V19SharedOpening (reportFields decodeReport observe report)
open GraphWire (frame)
open V19RoutineProofTotal (output)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def stride : Word → Word
  | [] => []
  | [b] => [b]
  | b::_::t => b::stride t

theorem stride_cons (b : Bool) (t : Word) : stride (b::t) = b :: stride (t.drop 1) := by
  cases t <;> rfl

theorem tabulate (n : ℕ) (v : Word) (h : v.length ≤ n) :
    (List.finRange n).flatMap (fun i => (v.drop (2*i.val)).take 1) = stride v := by
  induction n generalizing v with
  | zero =>
    obtain rfl : v = [] := by simpa using h
    rfl
  | succ n ih =>
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    have tail : (v.drop 2).length ≤ n := by rw [List.length_drop]; omega
    have f : (fun i : Fin n => (v.drop (2*i.succ.val)).take 1) =
        (fun i => ((v.drop 2).drop (2*i.val)).take 1) := by
      funext i
      rw [List.drop_drop,Fin.val_succ,show 2*(i.val+1) = 2+2*i.val by omega]
    simp only [f,ih _ tail]
    cases v with
    | nil => rfl
    | cons b v => exact (stride_cons b v).symm

def fields (v : Word) : Option (Word × Word) :=
  let n := leading (stride v)
  if 2*n < v.length then some ((stride (v.drop 1)).take n,v.drop (2*n+1)) else none

theorem agrees (v : Word) : reportFields v = fields v := by
  induction v using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons tag b v ih _ =>
    cases tag
    · rfl
    · rw [reportFields,ih]
      simp only [fields,stride,List.drop_succ_cons,List.drop_zero,leading,List.length_cons,
        stride_cons,List.take_succ_cons]
      rw [Nat.mul_succ,List.drop_succ_cons]
      split_ifs <;> first | rfl | omega

def save : Option (Word × Word) → Word
  | none => []
  | some (m,c) => frame m ++ c

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}

theorem parity (input : Fits r u) (V : Computes r u v) : Computes r u (fun x => stride (v x)) := by
  have N := len input V
  have h := room input N
  have j := V19CircuitProofTable.index input N
  have data := (V19RoutineProofPair.tail h).seq (V.restrict (fun i : Range (fun x => (v x).length) => i.1))
  have A := table input N (f := fun x i => ((v x).drop (2*i.val)).take 1)
    (take h (drop h data (times h (number h 2) j)) (number h 1))
  exact A.output (fun _ => tabulate _ _ le_rfl)

theorem parse (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => save (reportFields (v x))) := by
  have n := prefixLen input (parity input V)
  have a := times input (number input 2) n
  have test := natLt input a (len input V)
  have msg := take input (parity input (drop input V (number input 1))) n
  have ctrl := drop input V (plus input a (number input 1))
  apply (iteWord input test (cat input (wrap input msg) ctrl) (literal input [])).output
  intro x
  rw [agrees,fields]
  split <;> rfl

theorem decode (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => save (decodeReport (v x))) := by
  apply (byBit input (first input V) (parse input (drop input V (number input 1))) (literal input [])).output
  intro x
  cases v x with
  | nil => rfl
  | cons b t => cases b <;> rfl

theorem observed (input : Fits r u) (M : Machine) (V : Computes r u v) (N : Computes r u (digits n)) :
    Computes r u (fun x => (observe M (n x) (v x)).val) := by
  apply (V19RoutineProofTotal.machine input M V N).2.1.output
  intro x
  unfold observe
  split <;> simp_all only [output] <;> rfl

theorem label (input : Fits r u) (M : Machine) (V : Computes r u v) (N : Computes r u (digits n))
    {i : ∀ x, Fin (2^(q x))} (B : Computes r u (fun x => List.ofFn ((basis (q x)).symm (i x)))) :
    Computes r u (fun x => save (report M (n x) (v x) (i x))) :=
  decode input (observed input M (cat input V B) N)

end OwfCommit.V19DecodeProofReport
