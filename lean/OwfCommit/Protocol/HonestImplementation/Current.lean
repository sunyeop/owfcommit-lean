import OwfCommit.Protocol.HonestImplementation.Blocks

/-! Uniform dispatch to an in-range copy with a blank result after the last copy, or to the public fallback at small parameters. -/
namespace OwfCommit.HonestImplementationCurrent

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
open SharedCommitment (Copies)
open HonestImplementationShares (Sound localRead shareAt consistent batch decision)
open HonestImplementationSetup (Ready)
open HonestImplementationPrograms (Calendar)
open HonestImplementationSlots (slot position start)
open HonestImplementationShort (bit_eq)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a c : X → ℕ} {u v w : X → Word}

theorem select (input : Fits r u) (A : Computes r u (digits a)) (C : Computes r u (digits c))
    {g : ∀ x, Fin (c x) → Word}
    (D : ∀ {Y : Type} (p : Y → X) (i : ∀ y, Fin (c (p y))),
      Computes (fun y => r (p y)) (fun y => u (p y)) (digits fun y => (i y).val) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => g (p y) (i y))) :
    Computes r u (fun x => if h : a x < c x then g x ⟨a x,h⟩ else []) := by
  apply branch input (natLt input A C)
  · let p := Subtype.val (p := fun x => a x < c x)
    let i := fun y : {x // a x < c x} => (⟨a (p y),y.property⟩ : Fin (c (p y)))
    exact (D p i (A.restrict p)).output (fun y => by dsimp only; rw [dite_eq_left y.property])
  · let p := Subtype.val (p := fun x => ¬ a x < c x)
    exact (literal (Poly.restrict input p) []).output (fun y => by dsimp only; rw [dite_eq_right y.property])

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

theorem mode (input : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v)
    (regular : ∀ {Y : Type} (p : Y → X), (∀ y, ThresholdParameters.output (n (p y)) 0 < n (p y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => w (p y))) :
    Computes r u (fun x => if (ProtocolGrid.schedule K f).copies.normal (n x) then w x else v x) := by
  have H : Checks r u (fun x => (ProtocolGrid.schedule K f).copies.normal (n x) = true) :=
    transfer (HonestImplementationPrimitives.gate input N) (fun _ => (ProtocolGrid.normal_iff K f _).symm)
  apply branch input H
  · let p := Subtype.val (p := fun x => (ProtocolGrid.schedule K f).copies.normal (n x) = true)
    exact (regular p (fun i => (ProtocolGrid.normal_iff K f _).mp i.property)).output
      (fun i => (ite_eq_left i.property).symm)
  · let p := Subtype.val (p := fun x => ¬ (ProtocolGrid.schedule K f).copies.normal (n x) = true)
    exact (V.restrict p).output (fun i => (ite_eq_right i.property).symm)

end OwfCommit.HonestImplementationCurrent
