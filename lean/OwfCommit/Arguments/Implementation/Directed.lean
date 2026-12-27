import OwfCommit.Arguments.Implementation.Expand
import OwfCommit.Arguments.Implementation.Count

/-! Uniform evaluation of the directed-graph reduction on a supplied statement. Return the number of vertices and the adjacency bits in the exact opening order. -/
namespace OwfCommit.ArgumentImplementationDirected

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
open ArgumentImplementationGraph (arcs parsed statement extract)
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
  · apply (ArgumentImplementationExpand.table_bits input D M).output
    intro x
    rw [parsed]
    rfl

theorem target (C : Compiler R) (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u v) :
    Computes r u (digits fun x => (C.toBinary.toReduction.target (n x) (v x)).vertices) ∧
    Computes r u (fun x => List.ofFn (fun j =>
      (C.toBinary.toReduction.target (n x) (v x)).graph ((edgeOrder _).get j))) :=
  reader input (statement C input N V)

end OwfCommit.ArgumentImplementationDirected
