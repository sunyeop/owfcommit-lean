import V19BridgeProofGraph

/-! Finite arithmetic for the three-port expansion of a directed graph. The code reads both orientations and checks the six possible port patterns. -/
namespace OwfCommit.V19BridgeProofExpand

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
open V19BridgeProofGraph (arcs arc)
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
  ⟨V19RoutineProofSum.floor input A (number input 3),modulo input A (number input 3)⟩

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
  have L := V19RoutineProofPredicate.and input A1 (either input B0 B2)
  have M := V19RoutineProofPredicate.and input B1 (either input A0 A2)
  have D := V19RoutineProofPredicate.and input S (either input L M)
  have U := V19RoutineProofPredicate.and input A2 (V19RoutineProofPredicate.and input B0 F)
  have W := V19RoutineProofPredicate.and input B2 (V19RoutineProofPredicate.and input A0 R)
  exact either input D (either input U W)

theorem table_bits (input : Fits r u) (K : Computes r u (digits k)) (V : Computes r u v) :
    Computes r u (fun x => List.ofFn (fun j => expand (arcs (k x) (v x))
      ((edgeOrder _).get j))) := by
  let h := fun x => Expanded (k x)
  let m := fun x => entries (h x)
  have H : Computes r u (digits h) := times input (plus input K (number input 1)) (number input 3)
  have M := V19QueryProofBinary.count input H
  apply bits input M
  let E := fun i : Range m => (edgeOrder (h i.1)).get i.2
  have J := V19CircuitProofTable.index input M
  have T := room input M
  obtain ⟨A,B⟩ := V19QueryProofEdge.endpoints (i := fun i : Range m => i.2)
    T (lift input M H) J
  have W := (V19RoutineProofPair.tail T).seq (V.restrict (fun i : Range m => i.1))
  exact adjacent (fun i => (E i).val.1) (fun i => (E i).val.2) T (lift input M K) W A B

end OwfCommit.V19BridgeProofExpand
