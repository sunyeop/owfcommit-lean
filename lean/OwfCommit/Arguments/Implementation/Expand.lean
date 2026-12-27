import OwfCommit.Arguments.Implementation.Graph

/-! Finite arithmetic for the three-port expansion of a directed graph. The code reads both orientations and checks the six possible port patterns. -/
namespace OwfCommit.ArgumentImplementationExpand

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
open ArgumentImplementationGraph (arcs arc)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

variable {X : Type} {r n k : X → ℕ} {u v : X → Word}

theorem either {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
    (input : Fits r u) (A : Checks r u P) (B : Checks r u Q) :
    Checks r u (fun x => P x ∨ Q x) := by
  apply (iteWord input A (literal input [true]) B).output
  intro x
  by_cases h : P x <;> simp [h]

theorem same (a b : ∀ x, Fin (n x)) (input : Fits r u)
    (A : Computes r u (digits fun x => (a x).val))
    (B : Computes r u (digits fun x => (b x).val)) :
    Checks r u (fun x => a x = b x) :=
  transfer (natEq input A B) (fun _ => Fin.ext_iff.symm)

theorem port_fields (a : ∀ x, Fin (Expanded (k x))) (input : Fits r u)
    (A : Computes r u (digits fun x => (a x).val)) :
    Computes r u (digits fun x => (row (a x)).val) ∧
    Computes r u (digits fun x => (phase (a x)).val) :=
  ⟨WordAlgorithmSum.floor input A (number input 3),modulo input A (number input 3)⟩

theorem ports (a : ∀ x, Fin (Expanded (k x))) (input : Fits r u)
    (A : Computes r u (digits fun x => (a x).val)) :
    Checks r u (fun x => phase (a x) = 0) ∧ Checks r u (fun x => phase (a x) = 1) ∧
      Checks r u (fun x => phase (a x) = 2) := by
  have H := (port_fields a input A).2
  have make (j : Fin 3) := same (n := fun _ => 3) (fun x => phase (a x))
    (fun _ => j) input H (number input j.val)
  exact ⟨make 0,make 1,make 2⟩

theorem adjacent (a b : ∀ x, Fin (Expanded (k x))) (input : Fits r u)
    (K : Computes r u (digits k)) (V : Computes r u v)
    (A : Computes r u (digits fun x => (a x).val))
    (B : Computes r u (digits fun x => (b x).val)) :
    Checks r u (fun x => Adj (arcs (k x) (v x)) (a x) (b x)) := by
  have I := (port_fields a input A).1
  have J := (port_fields b input B).1
  obtain ⟨A0,A1,A2⟩ := ports a input A
  obtain ⟨B0,B1,B2⟩ := ports b input B
  have S := same (fun x => row (a x)) (fun x => row (b x)) input I J
  have F := arc (fun x => row (a x)) (fun x => row (b x)) input K V I J
  have R := arc (fun x => row (b x)) (fun x => row (a x)) input K V J I
  have L := WordAlgorithmPredicate.and input A1 (either input B0 B2)
  have M := WordAlgorithmPredicate.and input B1 (either input A0 A2)
  have D := WordAlgorithmPredicate.and input S (either input L M)
  have U := WordAlgorithmPredicate.and input A2 (WordAlgorithmPredicate.and input B0 F)
  have W := WordAlgorithmPredicate.and input B2 (WordAlgorithmPredicate.and input A0 R)
  exact either input D (either input U W)

theorem table_bits (input : Fits r u) (K : Computes r u (digits k)) (V : Computes r u v) :
    Computes r u (fun x => List.ofFn (fun j => expand (arcs (k x) (v x))
      ((edgeOrder _).get j))) := by
  let h := fun x => Expanded (k x)
  let m := fun x => entries (h x)
  have H : Computes r u (digits h) := times input (plus input K (number input 1)) (number input 3)
  have M := VerifierQueryBinary.count input H
  apply bits input M
  let E := fun i : Range m => (edgeOrder (h i.1)).get i.2
  have J := GateArithmeticTable.index input M
  have T := room input M
  obtain ⟨A,B⟩ := VerifierQueryEdge.endpoints (i := fun i : Range m => i.2)
    T (lift input M H) J
  have W := (WordAlgorithmPair.tail T).seq (V.restrict (fun i : Range m => i.1))
  exact adjacent (fun i => (E i).val.1) (fun i => (E i).val.2) T (lift input M K) W A B

end OwfCommit.ArgumentImplementationExpand
