import OwfCommit.Protocol.HonestImplementation.Stamp

/-! Compute a template record and an observed record, including the degenerate zero-by-zero interactive hash. -/
namespace OwfCommit.HonestImplementationStampCode

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open HonestImplementationToeplitz (asBits view)
open WordAlgorithmFold (fold)
open HonestImplementationPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open WordAlgorithmScan (prefixLen)
open HonestImplementationPrefix
open HonestImplementationNode (Node count trimWord)
open WordAlgorithmArray (front)
open HonestImplementationCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open HonestImplementationForest (nodes)
open WordAlgorithmGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open HonestImplementationForest (blank)
open NativeHonestTree (NodeSpec Shape)
open HonestImplementationStamp (mark observed template)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem flag (t : Transcript) (w : Word) :
    decide ((NativeTreeProtocol.lookup t w).length = w.length + t.length) =
      (decodeFrom t.length w.length 0 t).isSome := by
  rw [← HonestImplementationBack.erase,HonestImplementationBack.solve]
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
  have stored := WordAlgorithmPair.mk input K (WordAlgorithmPair.mk input O
    (WordAlgorithmPair.mk input S (WordAlgorithmPair.mk input C B)))
  exact HonestImplementationNode.makeNode (p := fun x => mark (i x) (h x) (o x) (s x) (c x) (ok x))
    input (WordAlgorithmHistory.empty input) stored (literal input []) I

theorem observedCode (input : Fits r u) (P : Node r u p) (V : Computes r u v) :
    Node r u (fun x => observed (v x).length (p x)) := by
  obtain ⟨T,J,S,K⟩ := HonestImplementationNode.parts input P
  have X := HonestImplementationLookup.lookup input T J
  have O := len input J
  have C := sizeOfTrace input T
  have check := natEq input (len input X) (plus input O C)
  exact form input (len input V) K O (len input S) C
    (check.output (fun _ => congrArg (fun b => [b]) (flag ..)))

theorem expectedCode (input : Fits r u)
    (I : Computes r u (digits fun x => (N x).inputWidth))
    (O : Computes r u (digits fun x => (N x).outputWidth))
    (K : Computes r u (digits fun x => (N x).hashWidth)) :
    Node r u (fun x => HonestImplementationStamp.expected (N x)) := by
  have W := times input (number input 7) I
  exact form input I K O (minus input W K) (minus input W O) (literal input [true])

end OwfCommit.HonestImplementationStampCode
