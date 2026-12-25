import V19HonestProofPrefix

/-! Read, assemble and delimit records with ordinary deterministic polynomial programs. -/
namespace OwfCommit.V19HonestProofNode

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19HonestProofPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open V19RoutineProofScan (prefixLen)
open V19HonestProofPrefix
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {p : X → NodeRecord}

abbrev Node (r : X → ℕ) (u : X → Word) (p : X → NodeRecord) :=
  Computes r u (fun x => TreeOpeningCodec.record (p x))

theorem trimWord (input : Fits r u) (W : Computes r u w) :
    Computes r u (fun x => trim (w x)) :=
  drop input W (plus input (prefixLen input W) (number input 1))

theorem count (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (fun x => unary (n x)) :=
  cat input N (literal input [false])

theorem makeNode (input : Fits r u) (T : History r u (fun x => (p x).transcript))
    (J : Computes r u (fun x => (p x).index)) (S : Computes r u (fun x => (p x).seed))
    (K : Computes r u (digits fun x => (p x).hashLength)) : Node r u p := by
  apply (cat input (cat input (cat input T (wrap input J)) (wrap input S)) (count input K)).output
  intro x
  rw [TreeOpeningCodec.record,transcript_eq]

theorem exchanges (input : Fits r u) (W : Computes r u w) :
    History r u (fun x => messages (w x)) ∧ Computes r u (fun x => pastMessages (w x)) := by
  have L := prefixLen input W
  have B := trimWord input W
  refine ⟨?_,scan input B (times input (number input 2) L)⟩
  let pairAt := fun x i => entryAt (trim (w x)) i
  have A : Computes r u (fun x => body (messages (w x))) := by
    have h := room input L
    have J := times h (number h 2) (V19CircuitProofTable.index input L)
    have V := (V19RoutineProofPair.tail h).seq
      (B.restrict (fun i : Range (fun x => leading (w x)) => i.1))
    have each := cat h (wrap h (field h V J)) (wrap h (field h V (plus h J (number h 1))))
    apply (table input L (f := fun x i => item (pairAt x i.val)) each).output
    intro x
    rw [body,messages,List.ofFn_eq_map,List.flatMap_map]
  exact make input (numEq L (fun x => by simp [messages])) A

theorem inspect (input : Fits r u) (W : Computes r u w) :
    Node r u (fun x => node (w x)) ∧ Computes r u (fun x => pastNode (w x)) := by
  obtain ⟨history,next⟩ := exchanges input W
  obtain ⟨idx,seed,_⟩ := V19RoutineProofScan.read input next
  obtain ⟨data,tail,_⟩ := V19RoutineProofScan.read input seed
  exact ⟨makeNode (p := fun x => node (w x)) input history idx data (prefixLen input tail),
    trimWord input tail⟩

theorem parts (input : Fits r u) (P : Node r u p) :
    History r u (fun x => (p x).transcript) ∧ Computes r u (fun x => (p x).index) ∧
    Computes r u (fun x => (p x).seed) ∧ Computes r u (digits fun x => (p x).hashLength) := by
  obtain ⟨T,V⟩ := exchanges input P
  have a := fun x => (messages_append (p x).transcript
    (frame (p x).index ++ (frame (p x).seed ++ unary (p x).hashLength)))
  have U : Computes r u (fun x => frame (p x).index ++ (frame (p x).seed ++ unary (p x).hashLength)) := by
    apply V.output
    intro x
    simpa only [TreeOpeningCodec.record,List.append_assoc] using (a x).2
  obtain ⟨J,U⟩ := V19RoutineProofScan.project input U
  obtain ⟨S,L⟩ := V19RoutineProofScan.project input U
  refine ⟨T.output ?_,J,S,numEq (prefixLen input L) ?_⟩
  · intro x
    exact congrArg record (by simpa only [TreeOpeningCodec.record,List.append_assoc] using (a x).1)
  · intro x
    simpa using leading_prefix (p x).hashLength []

theorem label (input : Fits r u) {H : X → Primitives} (O : Ops r u H)
    (P : Node r u p) (V : Computes r u v) :
    Computes r u (fun x => [labelMatches (H x) (p x) (v x)]) := by
  obtain ⟨T,J,S,K⟩ := parts input P
  exact V19HonestProofPrimitives.label input O T J S K V

end OwfCommit.V19HonestProofNode
