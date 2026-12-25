import V19BridgeProofExpand
import V19BridgeProofCount

/-! Uniform evaluation of the directed-graph reduction on a supplied statement. Return the number of vertices and the adjacency bits in the exact opening order. -/
namespace OwfCommit.V19BridgeProofDirected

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
open V19BridgeProofGraph (arcs parsed statement extract)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

def convert (I : Instance) : GraphInstance := ⟨Expanded I.1,expand I.2⟩

def encoded (G : GraphInstance) : Word := List.ofFn fun j => G.graph ((edgeOrder _).get j)

variable {X : Type} {r n : X → ℕ} {u v : X → Word} {R : Relation}

theorem reader (input : Fits r u) (V : Computes r u v) :
    Computes r u (digits fun x => (convert (decodeGraph (v x))).vertices) ∧
      Computes r u (fun x => encoded (convert (decodeGraph (v x)))) := by
  obtain ⟨D,M⟩ := extract input V
  constructor
  · apply (times input (plus input D (number input 1)) (number input 3)).output
    intro x
    dsimp only [digits]
    rw [parsed]
    rfl
  · apply (V19BridgeProofExpand.table_bits input D M).output
    intro x
    rw [parsed]
    rfl

theorem target (C : Compiler R) (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) :
    Computes r u (digits fun x => (C.toBinary.toReduction.target (n x) (v x)).vertices) ∧
    Computes r u (fun x => List.ofFn (fun j =>
      (C.toBinary.toReduction.target (n x) (v x)).graph ((edgeOrder _).get j))) :=
  reader input (statement C input N V)

end OwfCommit.V19BridgeProofDirected
