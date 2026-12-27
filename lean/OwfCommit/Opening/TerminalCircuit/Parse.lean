import OwfCommit.Opening.TerminalCircuit.Fields
import OwfCommit.Opening.TerminalCircuit.Metadata

/-! Uniform recovery of all the source fields and graph addresses for the
suffix. The saved slot is read from the actual queried edge endpoints. -/
namespace OwfCommit.TerminalCircuitParse

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open ArgumentImplementationFields
open ArgumentImplementationQuery (Saved headWord Parts separate)
open NPStreamSource (Frame)
open OpeningLiveSend (encode)
open WordAlgorithmHistory (History)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open GateArithmeticTable (room lift source extended)
open GraphAccessBasic (pos edge_pos pos_edge position Traces traceAt)
open HamiltonianProtocol MatrixGuess
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

open TerminalCircuitFields TerminalCircuitMetadata
open private OwfCommit.NPRowCodec.bitWord OwfCommit.NPRowCodec.bitVector_length
  from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram

variable {X : Type} {r n d h : X → ℕ} {u v w : X → Word}
  {f : X → Saved} {t : X → Transcript}

def graph (a : Saved) : Word := List.ofFn (fun i => a.graph.graph ((edgeOrder _).get i))
def indices (a : Saved) := a.remaining.map (fun e => (pos e).val)

theorem endPoints {e : ∀ x, Edge (h x)} (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => OwfCommit.SharedOpeningProgram.Query.edgeWord (e x))) :
    Computes r u (digits fun x => (pos (e x)).val) := by
  unfold OwfCommit.SharedOpeningProgram.Query.edgeWord at V
  obtain ⟨A,B⟩ := natural input V
  have p : Poly r h := size input H
  apply position (e := e) input H (number_of_repr input A (p.mono (fun x => (e x).val.1.isLt.le)))
  have bits := natural (n := fun x => (e x).val.2.val) (w := fun _ => []) input
    (B.output (fun _ => (List.append_nil _).symm))
  exact number_of_repr input bits.1 (p.mono (fun x => (e x).val.2.isLt.le))

theorem indexAt {a : Saved} {j : ℕ} (ok : Legal j a) (i : Fin (indices a).length) :
    (indices a).get i = (pos a.edge).val + 1 + i.val := by
  have eq := ok.tail
  change a.remaining = (edgeOrder _).drop ((pos a.edge).val + 1) at eq
  have lt := i.isLt
  simp only [indices,List.length_map,eq,List.length_drop] at lt
  let v : Fin (entries a.graph.vertices) := ⟨(pos a.edge).val+1+i.val,by
    change _ < (edgeOrder a.graph.vertices).length
    omega⟩
  have h := congrArg Fin.val (pos_edge v)
  simp only [indices,List.get_eq_getElem,List.getElem_map,eq,List.getElem_drop]
  exact h

theorem following (input : Fits r u) (ok : ∀ x, Legal (n x) (f x))
    (H : Computes r u (digits fun x => (f x).graph.vertices))
    (J : Computes r u (digits fun x => (pos (f x).edge).val)) :
    Data r u (fun _ => ones) (fun x => indices (f x)) := by
  have L := plus input J (number input 1)
  have N : Computes r u (digits fun x => (indices (f x)).length) := by
    apply numEq (minus input (VerifierQueryBinary.count input H) L)
    intro x
    rw [indices,List.length_map,(ok x).tail,List.length_drop]
    rfl
  apply WordAlgorithmSequence.build input N
  exact numEq (plus (room input N) (lift input N L) (GateArithmeticTable.index input N))
    (fun i => (indexAt (ok i.1) i.2).symm)

structure Fields (r : X → ℕ) (u : X → Word) (f : X → Saved) : Prop where
  statement : Computes r u (fun x => (f x).statement)
  vertices : Computes r u (digits fun x => (f x).graph.vertices)
  adjacency : Computes r u (fun x => graph (f x))
  repetition : Computes r u (digits fun x => (f x).repetition)
  earlier : Traces r u (fun x => (f x).earlier)
  selected : Computes r u (digits fun x => (pos (f x).edge).val)
  suffix : Data r u (fun _ => ones) (fun x => indices (f x))
  control : Computes r u (fun x => (f x).control)

theorem bitList {a : Saved} :
    encodeVector OwfCommit.NPRowCodec.bitWord (OwfCommit.GraphWire.edgeVector a.graph.graph) =
      graph a := by
  rw [list_eq]
  change List.flatMap (fun b => [b]) (graph a) = graph a
  simp

theorem parse (input : Fits r u) (ok : ∀ x, Legal (n x) (f x))
    (N : Computes r u (digits n)) (V : Computes r u (fun x => encode (n x) (d x) (f x))) :
    Fields r u f := by
  have P := separate (f := f) input V
  let h := fun x => (f x).graph.vertices
  let a := fun x => OwfCommit.GraphWire.edgeVector (f x).earlier
  have H : Computes r u (fun x => GateStream.unary (n x) ++ (frame (f x).statement ++
      (encodeNat (h x) ++ (encodeNat (f x).repetition ++ (encodeNat (d x) ++
      (graph (f x) ++ encodeVector encodeTranscript (a x))))))) := by
    apply (drop input P.header (number input 2)).output
    intro x
    simp only [headWord,List.append_assoc,bitList]
    rfl
  obtain ⟨S,after⟩ := project input (parameter input H).2
  obtain ⟨bits,rest⟩ := natural input after
  obtain ⟨repetitions,rest⟩ := natural input rest
  have data := (natural input rest).2
  have le (x : X) : (graph (f x)).length = (edgeOrder (h x)).length := List.length_ofFn
  have lim : Poly r h := by
    apply (((const _ 2).mul (fits_of_computes data input)).add (const _ 2)).mono
    intro x
    rw [List.length_append,le]
    exact (ArgumentImplementationQuery.vertex_bound _).trans (by omega)
  have lim' : Poly r (fun x => (f x).repetition) :=
    (((size input N).add (const _ 1)).pow 2).mono (fun x =>
      (ok x).repetition.le.trans (SequentialSoundness.logSquaredRounds_le _))
  have J := number_of_repr input bits lim
  have E := ArgumentImplementationQuery.edges input J
  have R : Computes r u (fun x => encodeVector encodeTranscript (a x)) := by
    apply (drop input data E).output
    intro x
    rw (occs := .pos [1]) [← le x]
    exact List.drop_left
  have I := endPoints (e := fun x => (f x).edge) input J P.selected
  exact ⟨S,J,prefixOf input data R,number_of_repr input repetitions lim',
    recoverRows (g := fun x => (f x).earlier) input J R,I,following input ok J I,P.control⟩

end OwfCommit.TerminalCircuitParse
