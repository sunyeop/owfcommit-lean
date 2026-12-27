import OwfCommit.Protocol.HonestImplementation.Slots

/-! Implement every copy, consistency and parity check in the underlying shared verifier. The separate public stop rule is applied later. -/
namespace OwfCommit.HonestImplementationVerify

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

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

include hf C W in
theorem entry (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Bit r u (fun x => consistent M (n x) (t x) (guess ((M).count (n x)) (w x)) (j x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := HonestImplementationSlots.history M (j := j) input T cal.span J
  have witness := field input V J
  have approval := HonestImplementationLocal.accepts input D L witness
  have pos := HonestImplementationSlots.position M (j := j) input cal.repetitions J
  have representative := HonestImplementationSlots.share M
    (i := fun x => ((M).pair (n x) (j x)).1) input V cal.repetitions pos
  exact both input approval (bit_eq input (HonestImplementationPeek.at_head input witness) representative)

include hf C W in
theorem repeated (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x) :
    Bit r u (fun x => batch M (n x) (t x) (b x) (guess ((M).count (n x)) (w x))) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have G := plus input cal.components (number input 1)
  have shares := HonestImplementationSlots.shares M (n := n) input V cal.repetitions G
  have parityCheck := bit_eq input (parityBits input shares) B
  let k := fun x => (M).count (n x)
  let p := fun i : Range k => i.1
  have h := room input cal.count
  have orig := WordAlgorithmPair.tail h
  have E := entry hf C W (n := fun i => n (p i)) (j := fun i => i.2)
    h (lift input cal.count N) (orig.seq (T.restrict p)) (orig.seq (V.restrict p))
    (fun i => normal (p i)) (GateArithmeticTable.index input cal.count)
  exact both input parityCheck (every input cal.count
    (b := fun x => consistent M (n x) (t x) (guess (k x) (w x))) E)

include hf C W in
theorem regular (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x) :
    Bit r u (fun x => (M).protocol.verify (n x) (t x) (b x) (w x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have full := natEq input (sizeOfTrace input T) (times input cal.count cal.span)
  have frames := same input V (WordAlgorithmRecords.reconstruct input cal.count V)
  have check := repeated hf C W input N T V B normal
  apply (both input (both input full frames) check).output
  intro x
  exact congrArg (fun z => [z]) (HonestImplementationShares.normal _ _ _ _
    (HonestImplementationSlots.sound A _) ((ProtocolGrid.normal_iff I.wire f _).mpr (normal x)) _).symm

theorem exceptional (input : Fits r u) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) (bad : ∀ x, ¬ ThresholdParameters.output (n x) 0 < n x) :
    Bit r u (fun x => (M).protocol.verify (n x) (t x) (b x) (w x)) := by
  have eq := WordAlgorithmHistory.equal input T (singleton input B (literal input []))
  have E := both input eq (same input V (literal input []))
  apply E.output
  intro x
  have mode : (M).normal (n x) = false := Bool.eq_false_iff.mpr
    (fun a => bad x ((ProtocolGrid.normal_iff I.wire f _).mp a))
  exact congrArg (fun z => [z]) ((Bool.eq_iff_iff.mpr
    (by simp only [decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq])).trans
    (HonestImplementationShares.direct _ _ _ _ mode _).symm)

include hf C W in
theorem verify (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) :
    Bit r u (fun x => (M).protocol.verify (n x) (t x) (b x) (w x)) := by
  apply branch input (HonestImplementationPrimitives.gate input N)
  · let p := Subtype.val (p := fun x => ThresholdParameters.output (n x) 0 < n x)
    exact regular hf C W (Poly.restrict input p) (N.restrict p) (T.restrict p)
      (V.restrict p) (B.restrict p) (fun i => i.property)
  · let p := Subtype.val (p := fun x => ¬ ThresholdParameters.output (n x) 0 < n x)
    exact exceptional (I := I) (f := f) (n := fun i => n (p i)) (Poly.restrict input p)
      (T.restrict p) (V.restrict p) (B.restrict p) (fun i => i.property)

end OwfCommit.HonestImplementationVerify
