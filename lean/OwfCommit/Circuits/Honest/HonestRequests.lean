import OwfCommit.Circuits.Honest.HonestEdges

/-!
# Online circuits for the graph protocol

The prover's next commitment message uses one edge tape and the rank
tape, with no knowledge of the challenge. Its final response is computed
on the actual previous exchanges. The verifier receives only public
data and the raw response, including malformed messages.
-/

namespace OwfCommit.CircuitHonest

open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack pair)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmScan (project)
open WordAlgorithmRelease (literal)
open WordAlgorithmTrace (record)
open HonestImplementationTiming (Protocol)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open SimulatorCoinsBits (ranks decode)
open ArgumentReduction (Relation)
open HamiltonianProtocol
open GraphWire (frame)
open MatrixGuess (entries)

set_option maxHeartbeats 170000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} {P : BitProtocol} {D : Compiler R}

theorem unpack {X : Type} {r n : X → ℕ} {u v : X → Message} (input : Fits r u)
    (I : Computes r u (fun x => pack (n x) (v x))) :
    Computes r u (digits n) ∧ Computes r u v := by
  have H : Fits r (pair n v) := fits_of_computes I input
  exact ⟨I.seq (WordAlgorithmPair.head H),I.seq (WordAlgorithmPair.tail H)⟩

structure Send (P : BitProtocol) (D : Compiler R) where
  n : ℕ
  x : Message
  rank : Bits (ranks n (D.toBinary.toReduction.target n x).vertices)
  position : Fin (entries (D.toBinary.toReduction.target n x).vertices)
  coins : Bits (P.senderCoins n)
  history : Transcript

namespace Send

def input (q : Send P D) : Message :=
  pack q.n (frame q.x ++ (frame (List.ofFn q.rank) ++
    pack q.position.val (frame (List.ofFn q.coins) ++ record q.history)))

def output (q : Send P D) : Message :=
  let G := D.toBinary.toReduction.target q.n q.x
  let bit := relabelGraph (decode q.n G.vertices q.rank) G.graph (Edges.edge q.position)
  P.send q.n bit q.coins q.history

theorem circuit (E : Protocol P) (C : Compiler R) : Realizes (input (P := P) (D := C)) output := by
  let r := fun q : Send P C => q.input.length
  have h : Fits r Send.input := self _
  obtain ⟨N,Z⟩ := unpack (n := Send.n)
    (v := fun q : Send P C => frame q.x ++ (frame (List.ofFn q.rank) ++
      pack q.position.val (frame (List.ofFn q.coins) ++ record q.history))) h (identity _ _)
  obtain ⟨X,U⟩ := project h Z
  obtain ⟨A,V⟩ := project h U
  obtain ⟨J,Y⟩ := unpack h V
  obtain ⟨S,T⟩ := project h Y
  obtain ⟨H,G⟩ := ArgumentImplementationDirected.target C h N X
  have B := SimulatorCoinsSelect.table (v := Send.rank) h N H A
  have bit := Edges.relabeledAt (h := fun q : Send P C => (C.toBinary.toReduction.target q.n q.x).vertices)
    (g := fun q => (C.toBinary.toReduction.target q.n q.x).graph)
    (π := fun q => decode q.n (C.toBinary.toReduction.target q.n q.x).vertices q.rank) (i := Send.position)
    h H G B J
  exact realizes_iff.mpr (invoke (t := Send.history) (v := Send.output) h E.code.send
    N T bit S (literal h []) (fun _ => E.code.send_ok _ _ _ _))

end Send

structure Respond (P : BitProtocol) (D : Compiler R) where
  sample : Translation D
  rank : Bits (ranks sample.n (D.toBinary.toReduction.target sample.n sample.x).vertices)
  sender : Edge (D.toBinary.toReduction.target sample.n sample.x).vertices → Bits (P.senderCoins sample.n)
  commitments : Commitments (D.toBinary.toReduction.target sample.n sample.x).vertices
  challenge : Bool

namespace Respond

def input (q : Respond P D) : Message :=
  pack q.sample.n (frame q.sample.x ++ (frame q.sample.w ++
    (frame (List.ofFn q.rank) ++ (frame (Edges.tapes q.sender) ++
      (frame (Edges.logs q.commitments) ++ [q.challenge])))))

def output (q : Respond P D) : Message :=
  let G := D.toBinary.toReduction.target q.sample.n q.sample.x
  Edges.response P q.sample.n G.graph q.sample.order (decode q.sample.n G.vertices q.rank)
    q.sender q.commitments q.challenge

theorem circuit (E : Protocol P) (C : Compiler R) :
    Realizes (input (P := P) (D := C)) output := by
  let r := fun q : Respond P C => q.input.length
  let rest := fun q : Respond P C => frame q.sample.x ++ (frame q.sample.w ++
    (frame (List.ofFn q.rank) ++ (frame (Edges.tapes q.sender) ++
      (frame (Edges.logs q.commitments) ++ [q.challenge]))))
  have h : Fits r (pair (fun q => q.sample.n) rest) := self _
  have N := WordAlgorithmPair.head h
  obtain ⟨X,U⟩ := project h (WordAlgorithmPair.tail h)
  obtain ⟨W,V⟩ := project h U
  obtain ⟨A,Y⟩ := project h V
  obtain ⟨S,Z⟩ := project h Y
  obtain ⟨T,B⟩ := project h Z
  obtain ⟨H,G⟩ := ArgumentImplementationDirected.target C h N X
  have π := SimulatorCoinsSelect.table (v := Respond.rank) h N H A
  have σ := Order.translated C h N X W (π := fun q => q.sample.order) (fun q => q.sample.ok)
  have tapes := Edges.readTapes (v := Respond.sender) h H S
  exact realizes_iff.mpr (Edges.compute (P := P) (n := fun q : Respond P C => q.sample.n)
    (h := fun q => (C.toBinary.toReduction.target q.sample.n q.sample.x).vertices)
    (g := fun q => (C.toBinary.toReduction.target q.sample.n q.sample.x).graph)
    (π := fun q => decode q.sample.n (C.toBinary.toReduction.target q.sample.n q.sample.x).vertices q.rank)
    (σ := fun q => q.sample.order) (s := Respond.sender) (t := Respond.commitments)
    (b := Respond.challenge) E h N H G π σ tapes T B)

end Respond

structure Check (D : Compiler R) where
  n : ℕ
  x : Message
  commitments : Commitments (D.toBinary.toReduction.target n x).vertices
  challenge : Bool
  answer : Message

namespace Check

def input (q : Check D) : Message :=
  pack q.n (frame q.x ++ (frame (Edges.logs q.commitments) ++ q.challenge :: q.answer))

def output (P : BitProtocol) (q : Check D) : Message :=
  [WireSoundness.verifier P q.n (D.toBinary.toReduction.target q.n q.x) q.commitments q.challenge q.answer]

theorem circuit {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) (C : Compiler R) :
    Realizes (input (D := C)) (output (protocol hf)) := by
  let r := fun q : Check C => q.input.length
  let rest := fun q : Check C => frame q.x ++ (frame (Edges.logs q.commitments) ++
    q.challenge :: q.answer)
  have h : Fits r (pair Check.n rest) := self _
  have N := WordAlgorithmPair.head h
  obtain ⟨X,U⟩ := project h (WordAlgorithmPair.tail h)
  obtain ⟨T,V⟩ := project h U
  have B : Computes r Check.input (fun q => [q.challenge]) := WordAlgorithmArray.front h V
  have M : Computes r Check.input Check.answer := V.seq (WordAlgorithmSlice.discard ..)
  obtain ⟨H,G⟩ := ArgumentImplementationDirected.target C h N X
  exact realizes_iff.mpr (GraphAccessWire.verifier
    (G := fun q : Check C => C.toBinary.toReduction.target q.n q.x) (t := Check.commitments)
    (n := Check.n) (b := Check.challenge) (m := Check.answer)
    (normalized hf).secure (TargetReductionEndpoint.code hf) (normalized hf).code h N H G T B M)

end Check

end OwfCommit.CircuitHonest
