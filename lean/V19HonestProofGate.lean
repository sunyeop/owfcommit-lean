import V19HonestProofSetup

/-! Compute both actual tree-code gate tests on arbitrary opening bytes, and expose the fields of accepted results. -/
namespace OwfCommit.V19HonestProofGate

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
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19HonestProofCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open V19HonestProofPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open V19HonestProofEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open V19HonestProofHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open V19HonestProofPublic (original root)
open V19HonestProofView (later)
open V19HonestProofCodec (Canonical)
open V19HonestProofStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open V19HonestProofGuard (Blueprint)
open V19PublicKey V19IndexedWireHash
open V19HonestProofSetup (Ready)
open V19HonestProofCodec (first_restore second_restore)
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
  apply (V19HonestProofRead.first_parse input D.engine W).2.output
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
  have A := V19HonestProofPublic.first input D.engine V
  apply (V19HonestProofPublic.firstRoot input N A).output
  intro x
  rw [(C x).read]

theorem wireFirst (input : Fits r u) (D : Ready r u S T) (V : Encoded r u T f) :
    History r u (fun x => (T x).firstWire ((T x).firstProof (f x))) := by
  obtain ⟨_,B,C⟩ := D.cert
  exact (V19HonestProofGuard.first input D.engine B D.widths.first V).output
    fun x => congrArg record ((C x).wire _).symm

theorem decodeSecond (input : Fits r u) (D : Ready r u S T)
    (V : Encoded r u T f) (W : Computes r u w) :
    Some r u (fun x => (T x).secondDecode (f x) (w x)) := by
  obtain ⟨_,_,C⟩ := D.cert
  apply (V19HonestProofRead.second_parse input D.engine V W).2.output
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
  have R := V19HonestProofPublic.second input D.engine A Y
  exact ⟨R.1,R.2.1,(V19HonestProofGuard.second input D.engine B D.widths.second A Y).output
    (fun x => congrArg record ((C x).trace _).symm),R.2.2.2⟩

end OwfCommit.V19HonestProofGate
