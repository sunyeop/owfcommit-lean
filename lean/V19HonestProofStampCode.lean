import V19HonestProofStamp

/-! Compute a template record and an observed record, including the degenerate zero-by-zero interactive hash. -/
namespace OwfCommit.V19HonestProofStampCode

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
open V19HonestProofNode (Node count trimWord)
open V19RoutineProofArray (front)
open V19HonestProofCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open V19HonestProofForest (nodes)
open V19RoutineProofGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open V19HonestProofForest (blank)
open NativeHonestTree (NodeSpec Shape)
open V19HonestProofStamp (mark observed template)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem flag (t : Transcript) (w : Word) :
    decide ((NativeTreeProtocol.lookup t w).length = w.length + t.length) =
      (decodeFrom t.length w.length 0 t).isSome := by
  rw [← V19HonestProofBack.erase,V19HonestProofBack.solve]
  cases e : decodeFrom t.length w.length 0 t with
  | some d => simp
  | none =>
    have ne : w.length + t.length ≠ 0 := by
      intro eq
      have a : t = [] := List.length_eq_zero_iff.mp (by omega)
      rw [a] at e
      contradiction
    simp [Ne.symm ne]

theorem mark_length (i h o s c : ℕ) (ok : Bool) :
    (TreeOpeningCodec.record (mark i h o s c ok)).length = i +
      (TreeOpeningCodec.record (mark 0 h o s c ok)).length := by
  simp only [TreeOpeningCodec.record,mark,List.length_append,unary,List.length_replicate]
  omega

theorem observed_length (i : ℕ) (p : NodeRecord) :
    (TreeOpeningCodec.record (observed i p)).length =
      i + (TreeOpeningCodec.record (observed 0 p)).length := mark_length .. 

variable {X : Type} {r i h o s c : X → ℕ} {u v : X → Word} {ok : X → Bool}
    {p : X → NodeRecord} {N : X → NodeSpec}

theorem form (input : Fits r u) (I : Computes r u (digits i)) (K : Computes r u (digits h))
    (O : Computes r u (digits o)) (S : Computes r u (digits s)) (C : Computes r u (digits c))
    (B : Computes r u (fun x => [ok x])) :
    Node r u (fun x => mark (i x) (h x) (o x) (s x) (c x) (ok x)) := by
  have stored := V19RoutineProofPair.mk input K (V19RoutineProofPair.mk input O
    (V19RoutineProofPair.mk input S (V19RoutineProofPair.mk input C B)))
  exact V19HonestProofNode.makeNode (p := fun x => mark (i x) (h x) (o x) (s x) (c x) (ok x))
    input (V19RoutineProofHistory.empty input) stored (literal input []) I

theorem observedCode (input : Fits r u) (P : Node r u p) (V : Computes r u v) :
    Node r u (fun x => observed (v x).length (p x)) := by
  obtain ⟨T,J,S,K⟩ := V19HonestProofNode.parts input P
  have X := V19HonestProofLookup.lookup input T J
  have O := len input J
  have C := sizeOfTrace input T
  have check := natEq input (len input X) (plus input O C)
  exact form input (len input V) K O (len input S) C
    (check.output (fun _ => congrArg (fun b => [b]) (flag ..)))

theorem expectedCode (input : Fits r u)
    (I : Computes r u (digits fun x => (N x).inputWidth))
    (O : Computes r u (digits fun x => (N x).outputWidth))
    (K : Computes r u (digits fun x => (N x).hashWidth)) :
    Node r u (fun x => V19HonestProofStamp.expected (N x)) := by
  have W := times input (number input 7) I
  exact form input I K O (minus input W K) (minus input W O) (literal input [true])

end OwfCommit.V19HonestProofStampCode
