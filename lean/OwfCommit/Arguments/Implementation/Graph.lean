import OwfCommit.Arguments.Implementation.Observe
import OwfCommit.Arguments.Reduction.UniformDirectedCompiler
import OwfCommit.Simulation.QueryCompiler.Edge

/-! Execute the directed statement compiler and recover the dense square arc matrix. Malformed strings yield the prescribed single vertex with no arcs. -/
namespace OwfCommit.ArgumentImplementationGraph

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open WordAlgorithmFrame (leading)
open WordAlgorithmScan (prefixLen)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmSum (floor modulo)
open GateArithmeticTable (room lift)
open VerifierInputField (after suffix flag first)
open UniformDirectedCompiler (Compiler statementInput)
open ArgumentReduction (Relation GraphInstance)
open HamiltonianProtocol MatrixGuess
open DirectedHamiltonian
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.DirectedHamiltonian.arcsFrom from OwfCommit.Arguments.Graph.DirectedHamiltonian

variable {X : Type} {r n k : X → ℕ} {u v : X → Word} {R : Relation}

theorem input_eq (n : ℕ) (v : Word) : statementInput n v =
    SharedOpening.reportFrame v (ones n) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    unfold statementInput at *
    simp only [UniformDirectedCompiler.field,List.cons_append,SharedOpening.reportFrame,ih]

theorem statement (C : Compiler R) (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) :
    Computes r u (fun x => C.toBinary.statement (n x) (v x)) := by
  have I : Computes r u (fun x => statementInput (n x) (v x)) :=
    (drop input (ArgumentImplementationObserve.reportEncoding input V N) (number input 1)).output
      (fun x => (input_eq ..).symm)
  have D := (WordAlgorithmTotal.machine input C.statements I (plus input N (len input V))).2.1
  apply D.output
  intro x
  change WordAlgorithmTotal.output (C.statements.run (n x + (v x).length)
    (statementInput (n x) (v x))) = (UniformDirectedCompiler.result C.statements
      (n x + (v x).length) (statementInput (n x) (v x))).output
  unfold UniformDirectedCompiler.result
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
  rw [decodeGraph,scanUnary_result,VerifierInputSource.unary_total]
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
    WordAlgorithmPredicate.and input (natLt input H (len input V))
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

end OwfCommit.ArgumentImplementationGraph
