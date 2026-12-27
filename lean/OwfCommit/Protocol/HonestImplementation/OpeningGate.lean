import OwfCommit.Protocol.HonestImplementation.Checked
import OwfCommit.Trees.ExchangeGrammar

/-! The extra first disclosure check is invoked exactly at the boundary specified by the public grammar. -/
namespace OwfCommit.HonestImplementationOpeningGate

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
open ExchangeGrammar (openingGate)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

theorem next_eq (p : Transcript) (j : ℕ) :
    (p[j]?).map Prod.snd = some [true] ↔
      (HonestImplementationPeek.get p j).2 = [true] := by
  unfold HonestImplementationPeek.get
  rw [List.headD_eq_head?_getD,List.head?_drop]
  cases p[j]? <;> simp

theorem phase (input : Fits r u) (P : History r u t) (A : Computes r u (digits a)) :
    Checks r u (fun x => ((t x)[a x]?).map Prod.snd = some [true]) := by
  have L := (HonestImplementationPeek.read input P A).2
  exact transfer (WordAlgorithmEqual.words input L (literal input [true]))
    (fun _ => (next_eq ..).symm)

theorem request (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    (W : Computes r u w) :
    Some r u (fun x => ((S x).parseHeader (r₁ := a x) (t x)).bind fun g =>
      (S x).checkedFirst (T x) (t x) g (w x)) := by
  apply bindFlag input (HonestImplementationHeaders.parse input D.widths P)
  intro Y p g hg
  have I := Poly.restrict input p
  have L := P.restrict p
  have R := D.sub p
  have G := HonestImplementationHeaders.unpack I R.widths L hg
  exact HonestImplementationChecked.checked I R G L (W.restrict p)

theorem gate (input : Fits r u) (D : Ready r u S T) (P : History r u t)
    (W : Computes r u w) :
    Bit r u (fun x => openingGate (T x) (S x) (t x) (w x)) := by
  have A := D.widths.first
  have K := natEq input (sizeOfTrace input P) (plus input A (number input 2))
  have F := phase input P (plus input A (number input 1))
  have R := WordAlgorithmPredicate.and input K F
  apply (iteWord input R (request input D P W) (yes input)).output
  intro x
  dsimp only [openingGate]
  split <;> simp_all only

end OwfCommit.HonestImplementationOpeningGate
