import OwfCommit.Arguments.Initialization.Tape
import OwfCommit.Arguments.GraphAccess.Basic
import OwfCommit.Simulation.RoundInput.Dimension

/-! Encoding the actual classical query of a graph sender. Dimensions of
private memories are serialized directly in binary. -/
namespace OwfCommit.ProverInitializationRow

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open GraphAccessBasic (Traces traceAt pos edge_pos)
open VerifierQueryBinary (numberField count transcript vector_eq)
open NPRowCodec (encodeNat encodeTranscript)
open VerifierInputField (unary)
open private OwfCommit.NPRowCodec.bitWord OwfCommit.NPRowCodec.natBits from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram

variable {X : Type} {r n p j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
  {t : ∀ i, Commitments (G i).vertices} {e : ∀ i, Edge (G i).vertices} {s : X → Transcript}


def vector (G : GraphInstance) := List.ofFn (fun i => G.graph ((edgeOrder _).get i))

def table {k : ℕ} (t : Commitments k) := List.ofFn (fun i => t ((edgeOrder _).get i))

def packRows {k : ℕ} (t : Commitments k) := serial record (table t)

def whereAt {k : ℕ} (es : List (Edge k)) := es.map (fun a => (pos a).val)

abbrev Edges (r : X → ℕ) (u : X → Word) {g : X → ℕ} (es : ∀ i, List (Edge (g i))) :=
  Data r u (fun _ => ones) (fun i => whereAt (es i))

structure Public (r : X → ℕ) (u : X → Word) (n : X → ℕ)
    (x : X → Word) (G : X → GraphInstance) (j : X → ℕ) : Prop where
  time : Computes r u (digits n)
  statement : Computes r u x
  vertices : Computes r u (digits fun i => (G i).vertices)
  graph : Computes r u (fun i => vector (G i))
  repetition : Computes r u (digits j)

theorem Public.restrict (A : Public r u n x G j) {Y : Type} (f : Y → X) :
    Public (fun i => r (f i)) (fun i => u (f i)) (fun i => n (f i)) (fun i => x (f i))
      (fun i => G (f i)) (fun i => j (f i)) :=
  ⟨A.time.restrict f,A.statement.restrict f,A.vertices.restrict f,A.graph.restrict f,A.repetition.restrict f⟩

theorem Public.rebase {v : X → Word} (A : Public r u n x G j) (V : Computes r v u) :
    Public r v n x G j :=
  ⟨V.seq A.time,V.seq A.statement,V.seq A.vertices,V.seq A.graph,V.seq A.repetition⟩

theorem pow_repr (k : ℕ) :
    RoundInputCodeBinary.repr (2^k) = true :: List.replicate k false := by
  have h : Nat.clog 2 (2^k) = k := Nat.clog_pow _ _ Nat.one_lt_two
  have w := (RoundInputCodeDimension.exact_power (2^k)).mpr (by rw [h])
  rw [RoundInputCodeBinary.length,h] at w
  have z (j : ℕ) : OwfCommit.NPRowCodec.natBits j 0 = List.replicate j false := by
    induction j with
    | zero => rfl
    | succ j ih => simp [OwfCommit.NPRowCodec.natBits,ih,List.replicate_succ]
  rw [RoundInputCodeBinary.repr,w,OwfCommit.NPRowCodec.natBits,Nat.mod_self,z]
  simp

theorem power (input : Fits r u) (P : Computes r u (digits p)) :
    Computes r u (fun i => encodeNat (2^p i)) := by
  apply (wrap input (cat input (literal input [true]) (uniformBits input P false))).output
  intro i
  rw [RoundInputCodeBinary.encoded,pow_repr]
  rfl

theorem bitVector (G : GraphInstance) :
    GraphWire.encodeVector OwfCommit.NPRowCodec.bitWord
      (OwfCommit.GraphWire.edgeVector G.graph) = vector G := by
  rw [vector_eq,vector,List.ofFn_eq_map,List.map_eq_flatMap]
  rfl

theorem traces {g : X → ℕ} {t : ∀ i, Commitments (g i)} (input : Fits r u)
    (H : Computes r u (digits g)) (T : Traces r u t) :
    Computes r u (fun i => GraphWire.encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector (t i))) := by
  let a := fun i => entries (g i)
  let p := fun i : Range a => i.1
  have L := count input H
  have K := room input L
  have Z := traceAt (t := fun i => t (p i)) (i := fun i => i.2) K
    ((WordAlgorithmPair.tail K).seq (T.restrict p)) (GateArithmeticTable.index input L)
  apply (WordAlgorithmTable.table (f := fun i q => encodeTranscript (t i ((edgeOrder _).get q)))
    input L (transcript K Z)).output
  intro i
  exact (vector_eq encodeTranscript _).symm

theorem edge {g : X → ℕ} {e : ∀ i, Edge (g i)} (input : Fits r u) (H : Computes r u (digits g))
    (E : Computes r u (digits fun i => (pos (e i)).val)) :
    Computes r u (fun i => OwfCommit.SharedOpeningProgram.Query.edgeWord (e i)) := by
  obtain ⟨U,V⟩ := VerifierQueryEdge.endpoints (i := fun i => pos (e i)) input H E
  apply (cat input (numberField input U) (numberField input V)).output
  intro i
  simp only [edge_pos]
  rfl

theorem row (input : Fits r u) (A : Public r u n x G j)
    (P : Computes r u (digits p)) (T : Traces r u t) (C : Computes r u c) :
    Computes r u (fun i => NPRowCodec.encode SharedOpening.controlCodec
      ⟨x i,G i,j i,t i,c i,2^p i⟩) := by
  have F := cat input (cat input (cat input (wrap input A.statement) (numberField input A.vertices))
    (numberField input A.repetition)) (power input P)
  have V := A.graph.output (w := fun i => GraphWire.encodeVector OwfCommit.NPRowCodec.bitWord
    (OwfCommit.GraphWire.edgeVector (G i).graph)) (fun i => (bitVector (G i)).symm)
  exact cat input (cat input (cat input F V) (traces input A.vertices T)) (wrap input C)

theorem send (input : Fits r u) (A : Public r u n x G j)
    (P : Computes r u (digits p)) (T : Traces r u t) (C : Computes r u c)
    (E : Computes r u (digits fun i => (pos (e i)).val)) (S : WordAlgorithmHistory.History r u s) :
    Computes r u (fun i => (Query.send (n i) ⟨x i,G i,j i,t i,c i,2^p i⟩ (e i) (s i)).encode) :=
  cat input (literal input [true,false]) (cat input
    (cat input (cat input (unary input A.time) (row (t := t) input A P T C))
      (edge (e := e) input A.vertices E)) (transcript input S))

theorem answer {b : X → Bool} (input : Fits r u) (A : Public r u n x G j)
    (P : Computes r u (digits p)) (T : Traces r u t) (C : Computes r u c)
    (B : Bit r u b) :
    Computes r u (fun i => (Query.answer (n i) ⟨x i,G i,j i,t i,c i,2^p i⟩ (b i)).encode) :=
  cat input (literal input [true,true])
    (cat input (cat input (unary input A.time) (row (t := t) input A P T C)) B)

end
end OwfCommit.ProverInitializationRow
