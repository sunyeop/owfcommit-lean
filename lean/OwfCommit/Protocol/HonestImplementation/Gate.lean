import OwfCommit.Protocol.HonestImplementation.Setup

/-! Compute both actual tree-code gate tests on arbitrary opening bytes, and expose the fields of accepted results. -/
namespace OwfCommit.HonestImplementationGate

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
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open HonestImplementationCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open HonestImplementationPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open HonestImplementationEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open HonestImplementationHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open HonestImplementationPublic (original root)
open HonestImplementationView (later)
open HonestImplementationCodec (Canonical)
open HonestImplementationStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open HonestImplementationGuard (Blueprint)
open PublicHashKey IndexedWireHash
open HonestImplementationSetup (Ready)
open HonestImplementationCodec (first_restore second_restore)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}
    {f : ∀ x, (T x).First} {z : X → Tree}

abbrev Encoded (r : X → ℕ) (u : X → Word)
    (T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)) (f : ∀ x, (T x).First) :=
  Computes r u (fun x => firstEncode ((T x).firstProof (f x)))

theorem decodeFirst (input : Fits r u) (D : Ready r u S T) (W : Computes r u w) :
    Some r u (fun x => (T x).firstDecode (w x)) := by
  obtain ⟨_,_,C⟩ := D.cert
  apply (HonestImplementationRead.first_parse input D.engine W).2.output
  intro x
  rw [← (C x).parse,Option.isSome_map]

theorem extract (D : Ready r u S T) (W : Computes r u w)
    (ok : ∀ x, (T x).firstDecode (w x) = some (f x)) : Encoded r u T f := by
  obtain ⟨_,_,C⟩ := D.cert
  exact W.output fun x => first_restore (C x) (ok x)

theorem rootBits (input : Fits r u) (D : Ready r u S T) (V : Encoded r u T f) :
    Computes r u (fun x => List.ofFn ((T x).firstRoot (f x))) := by
  obtain ⟨_,_,C⟩ := D.cert
  have N : Computes r u (digits n) := numEq (minus input D.widths.root (number input 1))
    (fun _ => Nat.add_sub_cancel ..)
  have A := HonestImplementationPublic.first input D.engine V
  apply (HonestImplementationPublic.firstRoot input N A).output
  intro x
  rw [(C x).read]

theorem wireFirst (input : Fits r u) (D : Ready r u S T) (V : Encoded r u T f) :
    History r u (fun x => (T x).firstWire ((T x).firstProof (f x))) := by
  obtain ⟨_,B,C⟩ := D.cert
  exact (HonestImplementationGuard.first input D.engine B D.widths.first V).output
    fun x => congrArg record ((C x).wire _).symm

theorem decodeSecond (input : Fits r u) (D : Ready r u S T)
    (V : Encoded r u T f) (W : Computes r u w) :
    Some r u (fun x => (T x).secondDecode (f x) (w x)) := by
  obtain ⟨_,_,C⟩ := D.cert
  apply (HonestImplementationRead.second_parse input D.engine V W).2.output
  intro x
  simp only [(C x).decode]

theorem afterSecond (input : Fits r u) (D : Ready r u S T)
    (V : Encoded r u T f) (W : Computes r u w)
    (ok : ∀ x, (T x).secondDecode (f x) (w x) = some (z x)) :
    Computes r u (fun x => (z x).firstIndex) ∧ Computes r u (fun x => (z x).secondIndex) ∧
    History r u (fun x => (T x).secondWire (z x)) ∧ Bit r u (fun x => (z x).verify (H x)) := by
  obtain ⟨_,B,C⟩ := D.cert
  have e := fun x => second_restore (C x) (ok x)
  have A : Computes r u (fun x => firstEncode (FirstTree.ofTree (z x))) :=
    V.output (fun x => congrArg firstEncode (e x).1.symm)
  have Y := W.output (fun x => (e x).2)
  have R := HonestImplementationPublic.second input D.engine A Y
  exact ⟨R.1,R.2.1,(HonestImplementationGuard.second input D.engine B D.widths.second A Y).output
    (fun x => congrArg record ((C x).trace _).symm),R.2.2.2⟩

end OwfCommit.HonestImplementationGate
