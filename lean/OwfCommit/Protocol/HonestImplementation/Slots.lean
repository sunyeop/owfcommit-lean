import OwfCommit.Protocol.HonestImplementation.Local
import OwfCommit.Protocol.HonestImplementation.Shares

/-! Compute the selected slot, its local history, share position and first repetition for a variable public schedule. -/
namespace OwfCommit.HonestImplementationSlots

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    (C : Copies) {j : ∀ x, Fin (C.count (n x))}
    {i : ∀ x, Fin (C.componentsPred (n x)+1)}

theorem sound (A : Schedule) (m : ℕ) : Sound A.copies m :=
  fun _ _ _ _ ok => HonestImplementationDecoder.sound ok

theorem position (input : Fits r u)
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (digits fun x => (C.pair (n x) (j x)).1.val) :=
  WordAlgorithmSum.floor input J R

theorem start (input : Fits r u)
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (I : Computes r u (digits fun x => (i x).val)) :
    Computes r u (digits fun x => ((C.pair (n x)).symm (i x,0)).val) := by
  apply numEq (times input R I)
  intro x
  exact (Nat.zero_add _).symm

theorem history (input : Fits r u) (P : History r u t)
    (S : Computes r u (digits fun x => C.span (n x)))
    (J : Computes r u (digits fun x => (j x).val)) :
    History r u (fun x => C.readCopy (n x) (t x) (j x)) :=
  headPart input (tailPart input P (times input J S)) S

theorem share (input : Fits r u) (W : Computes r u w)
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (I : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => shareAt C (n x) (guess (C.count (n x)) (w x)) (i x)) :=
  HonestImplementationPeek.at_head input (field input W (start C (i := i) input R I))

theorem shares (input : Fits r u) (W : Computes r u w)
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (G : Computes r u (digits fun x => C.componentsPred (n x)+1)) :
    Computes r u (fun x => List.ofFn (shareAt C (n x) (guess (C.count (n x)) (w x)))) := by
  apply WordAlgorithmTable.bits input G
  let q := fun i : Range (fun x => C.componentsPred (n x)+1) => i.1
  have h := room input G
  exact share C (n := fun i => n (q i)) (i := fun i => i.2) h
    ((WordAlgorithmPair.tail h).seq (W.restrict q)) (lift input G R) (GateArithmeticTable.index input G)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

theorem slot
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (code : Code I) (width : WidthCode d) (input : Fits r u) (N : Computes r u (digits n))
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Ready r u (fun x => (A).setup (n x)) (fun x =>
      (A).tree (n x) ((M).pair (n x) (j x)).1 ((M).pair (n x) (j x)).2) := by
  have cal := HonestImplementationPrograms.build f code width input N
  have B := position M (j := j) input cal.repetitions J
  exact HonestImplementationSetup.scheduled hf code width input N normal
    (i := fun x => ((M).pair (n x) (j x)).1) _ B

end OwfCommit.HonestImplementationSlots
