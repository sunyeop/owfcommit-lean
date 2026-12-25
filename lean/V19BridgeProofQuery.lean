import V19BridgeProofFields
import V19OpeningRequestBudget

/-! Reconstruct a graph sender invocation from the external request and the saved graph frame. The graph and all previous commitments are copied verbatim. -/
namespace OwfCommit.V19BridgeProofQuery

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
open V19BridgeProofFields
open V19NPStreamSource (Frame)
open V19OpeningLiveSend (graphQuery encode)
open V19NPRowCodec (edgeCount edgeCount_eq)
open HamiltonianProtocol (edgeOrder)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.V19NPRowCodec.bitWord OwfCommit.V19NPRowCodec.bitVector_length
  from V19NPRowCodec
open private OwfCommit.GraphWire.edgeVector from GraphWire
open private OwfCommit.V19SharedOpeningProgram.Query.edgeWord from V19SharedOpeningProgram
open private OwfCommit.V19OpeningLiveSend.edgeList from V19OpeningLiveSend
open private OwfCommit.V19UniformSender.Query.payload from V19UniformSender

abbrev Saved := Frame Message

def headWord (n d : ℕ) (f : Saved) : Word :=
  true::false::(V19GateStream.unary n ++ frame f.statement ++ encodeNat f.graph.vertices ++
    encodeNat f.repetition ++ encodeNat d ++
    encodeVector OwfCommit.V19NPRowCodec.bitWord (OwfCommit.GraphWire.edgeVector f.graph.graph) ++
    encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector f.earlier))

def edge (f : Saved) : Word := OwfCommit.V19SharedOpeningProgram.Query.edgeWord f.edge

def suffix (f : Saved) : Word := encodeTranscript [] ++
  (encodeNat f.remaining.length ++ OwfCommit.V19OpeningLiveSend.edgeList f.remaining)

theorem query_eq (n d : ℕ) (f : Saved) (t : Transcript) :
    (graphQuery n d f t).encode =
      headWord n d f ++ (frame f.control ++ (edge f ++ encodeTranscript t)) := by
  simp only [graphQuery,V19SharedOpeningProgram.Query.encode,V19NPRowCodec.encode,
    V19SharedOpening.controlCodec,headWord,edge,id,List.cons_append,List.append_assoc]

theorem saved_eq (n d : ℕ) (f : Saved) :
    encode n d f = headWord n d f ++ (frame f.control ++ (edge f ++ suffix f)) := by
  simp only [encode,query_eq,List.append_assoc,suffix]

theorem replace_eq (n d : ℕ) (f : Saved) (c : Word) :
    encode n d {f with control := c} = headWord n d f ++ (frame c ++ (edge f ++ suffix f)) := by
  rw [saved_eq]
  rfl

def query (n j : ℕ) (t : Transcript) (c : Word) := (V19UniformSender.Query.send n j t c).encode

variable {X : Type} {r n d j : X → ℕ} {u v w : X → Word}
  {f : X → Saved} {t : X → Transcript}

theorem external (input : Fits r u)
    (V : Computes r u (fun x => query (n x) (j x) (t x) (v x) ++ w x)) :
    Computes r u (digits n) ∧ Computes r u (fun x => encodeTranscript (t x)) ∧
    Computes r u v ∧ Computes r u w := by
  have H : Computes r u (fun x => encodeNat (j x) ++ (V19GateStream.unary (n x) ++
      (encodeTranscript (t x) ++ (frame (v x) ++ w x)))) := by
    apply (drop input V (number input 3)).output
    intro x
    simp only [query,V19UniformSender.Query.encode,OwfCommit.V19UniformSender.Query.payload,
      List.cons_append,List.append_assoc]
    rfl
  obtain ⟨N,more⟩ := parameter input (natural input H).2
  obtain ⟨T,fields⟩ := transcript input more
  exact ⟨N,T,project input fields⟩

theorem vertex_bound (h : ℕ) : h ≤ 2*(edgeOrder h).length+2 := by
  rw [← edgeCount_eq,edgeCount]
  by_cases e : h = 0
  · omega
  have := Nat.le_mul_of_pos_left (h-1) (by omega : 0 < h)
  omega

theorem edges (input : Fits r u) (H : Computes r u (digits n)) :
    Computes r u (digits fun x => (edgeOrder (n x)).length) :=
  numEq (V19RoutineProofSum.floor input (times input H (minus input H (number input 1)))
    (number input 2)) (fun _ => edgeCount_eq _)

theorem afterHead (input : Fits r u)
    (V : Computes r u (fun x => headWord (n x) (d x) (f x) ++ w x)) :
    Computes r u w := by
  let h := fun x => (f x).graph.vertices
  let g := fun x => encodeVector OwfCommit.V19NPRowCodec.bitWord
    (OwfCommit.GraphWire.edgeVector (f x).graph.graph)
  let a := fun x => OwfCommit.GraphWire.edgeVector (f x).earlier
  have H : Computes r u (fun x => V19GateStream.unary (n x) ++ (frame (f x).statement ++
      (encodeNat (h x) ++ (encodeNat (f x).repetition ++ (encodeNat (d x) ++
      (g x ++ (encodeVector encodeTranscript (a x) ++ w x))))))) := by
    apply (drop input V (number input 2)).output
    intro x
    simp only [headWord,List.cons_append,List.append_assoc]
    rfl
  obtain ⟨bits,rest⟩ := natural input (project input (parameter input H).2).2
  have data := (natural input (natural input rest).2).2
  have le (x : X) : (g x).length = (edgeOrder (h x)).length :=
    OwfCommit.V19NPRowCodec.bitVector_length _
  have size : Poly r h := by
    apply (((const _ 2).mul (fits_of_computes data input)).add (const _ 2)).mono
    intro x
    rw [List.length_append,le]
    exact (vertex_bound _).trans (by omega)
  have E := edges input (number_of_repr input bits size)
  apply pastVector (a := a) input E
  apply (drop input data E).output
  intro x
  rw (occs := .pos [1]) [← le x]
  exact List.drop_left

structure Parts (r : X → ℕ) (u : X → Word) (n d : X → ℕ) (f : X → Saved) : Prop where
  header : Computes r u (fun x => headWord (n x) (d x) (f x))
  control : Computes r u (fun x => (f x).control)
  selected : Computes r u (fun x => edge (f x))
  remaining : Computes r u (fun x => edge (f x) ++ suffix (f x))

theorem separate (input : Fits r u) (V : Computes r u (fun x => encode (n x) (d x) (f x))) :
    Parts r u n d f := by
  simp only [saved_eq] at V
  have tail := afterHead input V
  obtain ⟨ctrl,next⟩ := project input tail
  refine ⟨prefixOf input V tail,ctrl,prefixOf input next ?_,next⟩
  simp only [edge,OwfCommit.V19SharedOpeningProgram.Query.edgeWord,List.append_assoc] at next
  exact (natural input (natural input next).2).2

theorem Parts.invoke (input : Fits r u) (P : Parts r u n d f)
    (T : Computes r u (fun x => encodeTranscript (t x))) :
    Computes r u (fun x => (graphQuery (n x) (d x) (f x) (t x)).encode) :=
  (cat input P.header (cat input (wrap input P.control) (cat input P.selected T))).output
    (fun _ => (query_eq ..).symm)

theorem Parts.replace (input : Fits r u) (P : Parts r u n d f) (C : Computes r u v) :
    Computes r u (fun x => encode (n x) (d x) {(f x) with control := v x}) :=
  (cat input P.header (cat input (wrap input C) P.remaining)).output
    (fun _ => (replace_eq ..).symm)

end OwfCommit.V19BridgeProofQuery
