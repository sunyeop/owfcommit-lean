import OwfCommit.Circuits.Gates.CanonicalGateStream
import OwfCommit.Machines.WordAlgorithms.Data
import OwfCommit.Machines.WordAlgorithms.Fold

/-! Extract candidate addressed instructions. The block parser will compare the full re-encoding to the input. -/
namespace OwfCommit.VerifierInputField

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def after (v : Word) : Word := v.drop (leading v+1)
def flag (v : Word) : Bool := decide (v.take 1 = [true])
def tag (v : Word) : Word := v.take 3

def gate (op : Word) (a b c : ℕ) : Raw :=
  if op = [false,false,false] then .h a
  else if op = [false,false,true] then .t a
  else if op = [false,true,false] then .x a
  else if op = [false,true,true] then .cnot a b
  else .toffoli a b c

def peek (v : Word) : RawStep :=
  let p := v.drop 4
  ⟨gate (tag v) (leading p) (leading (after p)) (leading (after (after p))), flag (v.drop 3)⟩

theorem unary_append (i : ℕ) (v : Word) : GateStream.unary i ++ v = pack i v := by
  simp [GateStream.unary,pack,ones]

@[simp] theorem after_pack (i : ℕ) (v : Word) : after (pack i v) = v := by
  rw [after,leading_pack,← unary_append]
  have l : (GateStream.unary i).length = i+1 := by simp [GateStream.unary]
  rw [← l,List.drop_left]

theorem flag_cons (b : Bool) (v : Word) : flag (b::v) = b := by cases b <;> rfl

theorem peek_ok (s : RawStep) (v : Word) : peek (encodeStep s ++ v) = s := by
  obtain ⟨g,inv⟩ := s
  cases g with
  | h i =>
    change RawStep.mk (gate [false,false,false] (leading ((GateStream.unary i ++ []) ++ v)) _ _)
      (flag (inv :: _)) = _
    rw [flag_cons,List.append_nil,unary_append,leading_pack]
    rfl
  | t i =>
    change RawStep.mk (gate [false,false,true] (leading ((GateStream.unary i ++ []) ++ v)) _ _)
      (flag (inv :: _)) = _
    rw [flag_cons,List.append_nil,unary_append,leading_pack]
    rfl
  | x i =>
    change RawStep.mk (gate [false,true,false] (leading ((GateStream.unary i ++ []) ++ v)) _ _)
      (flag (inv :: _)) = _
    rw [flag_cons,List.append_nil,unary_append,leading_pack]
    rfl
  | cnot i j =>
    let t := (GateStream.unary i ++ (GateStream.unary j ++ [])) ++ v
    change RawStep.mk (gate [false,true,true] (leading t) (leading (after t)) _) (flag (inv :: _)) = _
    simp only [flag_cons,t,List.append_nil,List.append_assoc]
    simp only [unary_append,leading_pack,after_pack]
    rfl
  | toffoli i j k =>
    let t := (GateStream.unary i ++ (GateStream.unary j ++ (GateStream.unary k ++ []))) ++ v
    change RawStep.mk (gate [true,false,false] (leading t) (leading (after t))
      (leading (after (after t)))) (flag (inv :: _)) = _
    simp only [flag_cons,t,List.append_nil,List.append_assoc]
    simp only [unary_append,leading_pack,after_pack]
    rfl

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}

theorem suffix (input : Fits r u) (V : Computes r u v) : Computes r u (fun x => after (v x)) :=
  drop input V (plus input (prefixLen input V) (number input 1))

theorem first (input : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => [flag (v x)]) :=
  words input (take input V (number input 1)) (literal input [true])

theorem unary (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => GateStream.unary (n x)) :=
  cat input N (literal input [false])

end OwfCommit.VerifierInputField
