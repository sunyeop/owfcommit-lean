import V19BridgeProofObserve
import V19UniformDirectedCompiler
import V19QueryProofEdge

/-! Execute the directed statement compiler and recover the dense square arc matrix. Malformed strings yield the prescribed single vertex with no arcs. -/
namespace OwfCommit.V19BridgeProofGraph

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19RoutineProofFrame (leading)
open V19RoutineProofScan (prefixLen)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofSum (floor modulo)
open V19CircuitProofTable (room lift)
open V19DecodeProofField (after suffix flag first)
open V19UniformDirectedCompiler (Compiler statementInput)
open ArgumentReduction (Relation GraphInstance)
open HamiltonianProtocol MatrixGuess
open DirectedHamiltonian
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.DirectedHamiltonian.arcsFrom from DirectedHamiltonian

variable {X : Type} {r n k : X → ℕ} {u v : X → Word} {R : Relation}

theorem input_eq (n : ℕ) (v : Word) : statementInput n v =
    V19SharedOpening.reportFrame v (ones n) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    unfold statementInput at *
    simp only [V19UniformDirectedCompiler.field,List.cons_append,V19SharedOpening.reportFrame,ih]

theorem statement (C : Compiler R) (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) :
    Computes r u (fun x => C.toBinary.statement (n x) (v x)) := by
  have I : Computes r u (fun x => statementInput (n x) (v x)) :=
    (drop input (V19BridgeProofObserve.reportEncoding input V N) (number input 1)).output
      (fun x => (input_eq ..).symm)
  have D := (V19RoutineProofTotal.machine input C.statements I (plus input N (len input V))).2.1
  apply D.output
  intro x
  change V19RoutineProofTotal.output (C.statements.run (n x + (v x).length)
    (statementInput (n x) (v x))) = (V19UniformDirectedCompiler.result C.statements
      (n x + (v x).length) (statementInput (n x) (v x))).output
  unfold V19UniformDirectedCompiler.result
  cases C.statements.run _ _ <;> rfl

def valid (v : Word) :=
  leading v < v.length ∧ (after v).length = (leading v+1)*(leading v+1)

instance (v : Word) : Decidable (valid v) := by unfold valid; infer_instance

def order (v : Word) := if valid v then leading v else 0

def matrix (v : Word) := if valid v then after v else []

def arcs (k : ℕ) (v : Word) : Digraph k := OwfCommit.DirectedHamiltonian.arcsFrom v

def dense (k : ℕ) (v : Word) : Instance := ⟨k,arcs k v⟩

theorem parsed (v : Word) :
    decodeGraph v = ⟨order v,arcs (order v) (matrix v)⟩ := by
  have empty : arcs 0 [] = fun _ _ => false := by
    funext a b
    simp [arcs,OwfCommit.DirectedHamiltonian.arcsFrom]
  change decodeGraph v = dense (order v) (matrix v)
  rw [decodeGraph,scanUnary_result,V19DecodeProofSource.unary_total]
  by_cases lt : leading v < v.length
  · rw [ite_eq_left lt]
    by_cases eq : (after v).length = (leading v+1)*(leading v+1)
    · simp [order,matrix,valid,lt,eq]
      rfl
    · simp [order,matrix,valid,lt,eq]
      rw [dense,empty]
  · simp [order,matrix,valid,lt]
    rw [dense,empty]

theorem extract (input : Fits r u) (V : Computes r u v) :
    Computes r u (digits fun x => order (v x)) ∧ Computes r u (fun x => matrix (v x)) := by
  have H := prefixLen input V
  have A := suffix input V
  have K := plus input H (number input 1)
  have D : Checks r u (fun x => valid (v x)) :=
    V19RoutineProofPredicate.and input (natLt input H (len input V))
      (natEq input (len input A) (times input K K))
  refine ⟨(iteWord input D H (number input 0)).output ?_,iteWord input D A (literal input [])⟩
  intro x
  by_cases h : valid (v x) <;> simp [order,digits,h]

theorem flag_at (v : Word) (i : ℕ) :
    flag (v.drop i) = v[i]?.getD false := by
  induction v generalizing i with
  | nil => simp [flag]
  | cons b v ih =>
    cases i with
    | zero => cases b <;> rfl
    | succ i => simpa using ih i

theorem arc (a b : ∀ x, Fin (k x+1)) (input : Fits r u)
    (K : Computes r u (digits k)) (V : Computes r u v)
    (A : Computes r u (digits fun x => (a x).val)) (B : Computes r u (digits fun x => (b x).val)) :
    Checks r u (fun x => arcs (k x) (v x) (a x) (b x) = true) := by
  have I := plus input B (times input (plus input K (number input 1)) A)
  apply (first input (drop input V I)).output
  intro x
  simp only [arcs,OwfCommit.DirectedHamiltonian.arcsFrom,scanArc_result,flag_at]
  change [(v x)[(finProdFinEquiv (a x,b x)).val]?.getD false] = _
  cases (v x)[(finProdFinEquiv (a x,b x)).val]?.getD false <;> rfl

end OwfCommit.V19BridgeProofGraph
