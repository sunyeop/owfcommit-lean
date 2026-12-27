import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Opening.OpeningRequestBudget

/-! Reconstruct a graph sender invocation from the external request and the saved graph frame. The graph and all previous commitments are copied verbatim. -/
namespace OwfCommit.ArgumentImplementationQuery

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
open ArgumentImplementationFields
open NPStreamSource (Frame)
open OpeningLiveSend (graphQuery encode)
open NPRowCodec (edgeCount edgeCount_eq)
open HamiltonianProtocol (edgeOrder)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.NPRowCodec.bitWord OwfCommit.NPRowCodec.bitVector_length
  from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
open private OwfCommit.SharedOpeningProgram.Query.edgeWord from OwfCommit.Model.SharedOpeningProgram
open private OwfCommit.OpeningLiveSend.edgeList from OwfCommit.Opening.OpeningLiveSend
open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine

abbrev Saved := Frame Message

def headWord (n d : ℕ) (f : Saved) : Word :=
  true::false::(GateStream.unary n ++ frame f.statement ++ encodeNat f.graph.vertices ++
    encodeNat f.repetition ++ encodeNat d ++
    encodeVector OwfCommit.NPRowCodec.bitWord (OwfCommit.GraphWire.edgeVector f.graph.graph) ++
    encodeVector encodeTranscript (OwfCommit.GraphWire.edgeVector f.earlier))

def edge (f : Saved) : Word := OwfCommit.SharedOpeningProgram.Query.edgeWord f.edge

def suffix (f : Saved) : Word := encodeTranscript [] ++
  (encodeNat f.remaining.length ++ OwfCommit.OpeningLiveSend.edgeList f.remaining)

theorem query_eq (n d : ℕ) (f : Saved) (t : Transcript) :
    (graphQuery n d f t).encode =
      headWord n d f ++ (frame f.control ++ (edge f ++ encodeTranscript t)) := by
  simp only [graphQuery,SharedOpeningProgram.Query.encode,NPRowCodec.encode,
    SharedOpening.controlCodec,headWord,edge,id,List.cons_append,List.append_assoc]

theorem saved_eq (n d : ℕ) (f : Saved) :
    encode n d f = headWord n d f ++ (frame f.control ++ (edge f ++ suffix f)) := by
  simp only [encode,query_eq,List.append_assoc,suffix]

theorem replace_eq (n d : ℕ) (f : Saved) (c : Word) :
    encode n d {f with control := c} = headWord n d f ++ (frame c ++ (edge f ++ suffix f)) := by
  rw [saved_eq]
  rfl

def query (n j : ℕ) (t : Transcript) (c : Word) := (SenderMachine.Query.send n j t c).encode

variable {X : Type} {r n d j : X → ℕ} {u v w : X → Word}
  {f : X → Saved} {t : X → Transcript}

theorem external (input : Fits r u)
    (V : Computes r u (fun x => query (n x) (j x) (t x) (v x) ++ w x)) :
    Computes r u (digits n) ∧ Computes r u (fun x => encodeTranscript (t x)) ∧
    Computes r u v ∧ Computes r u w := by
  have H : Computes r u (fun x => encodeNat (j x) ++ (GateStream.unary (n x) ++
      (encodeTranscript (t x) ++ (frame (v x) ++ w x)))) := by
    apply (drop input V (number input 3)).output
    intro x
    simp only [query,SenderMachine.Query.encode,OwfCommit.SenderMachine.Query.payload,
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
  numEq (WordAlgorithmSum.floor input (times input H (minus input H (number input 1)))
    (number input 2)) (fun _ => edgeCount_eq _)

theorem afterHead (input : Fits r u)
    (V : Computes r u (fun x => headWord (n x) (d x) (f x) ++ w x)) :
    Computes r u w := by
  let h := fun x => (f x).graph.vertices
  let g := fun x => encodeVector OwfCommit.NPRowCodec.bitWord
    (OwfCommit.GraphWire.edgeVector (f x).graph.graph)
  let a := fun x => OwfCommit.GraphWire.edgeVector (f x).earlier
  have H : Computes r u (fun x => GateStream.unary (n x) ++ (frame (f x).statement ++
      (encodeNat (h x) ++ (encodeNat (f x).repetition ++ (encodeNat (d x) ++
      (g x ++ (encodeVector encodeTranscript (a x) ++ w x))))))) := by
    apply (drop input V (number input 2)).output
    intro x
    simp only [headWord,List.cons_append,List.append_assoc]
    rfl
  obtain ⟨bits,rest⟩ := natural input (project input (parameter input H).2).2
  have data := (natural input (natural input rest).2).2
  have le (x : X) : (g x).length = (edgeOrder (h x)).length :=
    OwfCommit.NPRowCodec.bitVector_length _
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
  simp only [edge,OwfCommit.SharedOpeningProgram.Query.edgeWord,List.append_assoc] at next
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

end OwfCommit.ArgumentImplementationQuery
