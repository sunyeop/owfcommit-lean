import OwfCommit.Protocol.HonestImplementation.Response

/-! Reusable dispatch at the three public stages separating the two phases. Optional outputs use an explicit default. -/
namespace OwfCommit.HonestImplementationRoute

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
open HonestImplementationRules (size_flag)
open HonestImplementationTraverse (Traversal)
open HonestImplementationReplies (response)
open NativeTape (Reader)
open HonestImplementationResponse (Source)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def route (m a : ℕ) (x y z v w : Word) : Word :=
  if m < a then x else
  if m-a = 0 then y else
  if m-a = 1 then z else
  if m-a = 2 then v else w

variable {X : Type} {r m a : X → ℕ} {u v w x y z : X → Word}
    {A : X → Type} {o : ∀ i, Option (A i)} {g : ∀ i, A i → Word}

theorem dispatch (input : Fits r u) (M : Computes r u (digits m)) (L : Computes r u (digits a))
    (F : Computes r u x) (G : Computes r u y) (H : Computes r u z)
    (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun i => route (m i) (a i) (x i) (y i) (z i) (v i) (w i)) := by
  have J := minus input M L
  exact iteWord input (natLt input M L) F (iteWord input (natEq input J (number input 0)) G
    (iteWord input (natEq input J (number input 1)) H
      (iteWord input (natEq input J (number input 2)) V W)))

theorem optional (input : Fits r u) (C : Some r u o)
    (Y : ∀ {Y : Type} (p : Y → X) (a : ∀ y, A (p y)), (∀ y, o (p y) = some (a y)) →
      Computes (fun y => r (p y)) (fun y => u (p y)) (fun y => g (p y) (a y))) :
    Computes r u (fun i => ((o i).map (g i)).getD []) := by
  apply defaultCase input C (literal input [])
  · intro i e
    simp [e]
  · intro B p a e
    exact (Y p a e).output (fun i => by simp [e i])

variable {n b s d : X → ℕ} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

theorem secondPartData (input : Fits r u) (D : Widths r u S a b) (P : History r u t) :
    History r u (fun i => secondPart (r₁ := a i) (r₂ := b i) (t i)) :=
  headPart input (tailPart input P (plus input D.first (number input 3))) D.second

theorem offset (input : Fits r u) (D : Widths r u S a b) (P : History r u t) :
    Computes r u (digits fun i => (t i).length - a i - 3) :=
  minus input (minus input (sizeOfTrace input P) D.first) (number input 3)

end

end OwfCommit.HonestImplementationRoute
