import OwfCommit.Protocol.HonestImplementation.Format
import OwfCommit.Protocol.HonestImplementation.Verify

/-! Generate both public stop decisions at any observed prefix, including out-of-range copies and fallback lengths. -/
namespace OwfCommit.HonestImplementationNext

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

open HonestImplementationRules (side size_flag)
open HonestImplementationTraverse (Traversal)
open ExchangeGrammar (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ExchangeGrammar.next
  OwfCommit.ExchangeGrammar.localNext
  OwfCommit.ExchangeGrammar.reject
  OwfCommit.ExchangeGrammar.direct from OwfCommit.Trees.ExchangeGrammar

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

include hf C W in
theorem localStep (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (send : Bool) (V : Computes r u w) (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Bit r u (fun x => side send (w x) (OwfCommit.ExchangeGrammar.localNext I.wire f (n x) (normal x) (j x)
      ((M).readCopy (n x) (t x) (j x)))) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := HonestImplementationSlots.history M (j := j) input P cal.span J
  have pos := HonestImplementationSlots.position M (j := j) input cal.repetitions J
  have B := HonestImplementationTraverse.scheduled (f := f) C W input N normal
    (i := fun x => ((M).pair (n x) (j x)).1) pos
  have K := HonestImplementationFormat.atStep input B D.widths L send V
  cases send
  · exact K
  · exact both input K (HonestImplementationOpeningGate.gate input D L V)

include hf C W in
theorem normalStep (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (send : Bool) (V : Computes r u w) (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x) :
    Bit r u (fun x => side send (w x) (OwfCommit.ExchangeGrammar.next I.wire f (n x) (t x))) := by
  have cal := HonestImplementationPrograms.build f C W input N
  let a := fun x => (t x).length / (M).span (n x)
  let valid := fun x => a x < (M).count (n x)
  have J := WordAlgorithmSum.floor input (sizeOfTrace input P) cal.span
  apply branch input (natLt input J cal.count)
  · let p := Subtype.val (p := valid)
    let j := fun i : Subtype valid => (⟨a (p i),i.property⟩ : Fin ((M).count (n (p i))))
    apply (localStep hf C W (n := fun i => n (p i)) (j := j) (Poly.restrict input p)
      (N.restrict p) (P.restrict p) send (V.restrict p) (fun i => normal (p i)) (J.restrict p)).output
    intro i
    dsimp only [OwfCommit.ExchangeGrammar.next]
    rw [dite_eq_left (normal (p i))]
    rw [dite_eq_left i.property]
  · let p := Subtype.val (p := fun x => ¬ valid x)
    apply (no (Poly.restrict input p)).output
    intro i
    dsimp only [OwfCommit.ExchangeGrammar.next]
    rw [dite_eq_left (normal (p i))]
    rw [dite_eq_right i.property]
    cases send <;> rfl

theorem fallback (input : Fits r u) (P : History r u t) (send : Bool) (V : Computes r u w)
    (bad : ∀ x, ¬ ThresholdParameters.output (n x) 0 < n x) :
    Bit r u (fun x => side send (w x) (OwfCommit.ExchangeGrammar.next I.wire f (n x) (t x))) := by
  have B : Bit r u (fun x => side send (w x) OwfCommit.ExchangeGrammar.direct) := by
    cases send
    · exact HonestImplementationPeek.if_empty input V
    · exact size_flag input V (number input 1)
  have E := natEq input (sizeOfTrace input P) (number input 0)
  apply (both input E B).output
  intro x
  dsimp only [OwfCommit.ExchangeGrammar.next]
  rw [dite_eq_right (bad x)]
  by_cases e : (t x).length = 0
  · have he := List.length_eq_zero_iff.mp e
    simp [he]
  · have he : (t x).isEmpty ≠ true := by simpa using e
    rw [ite_eq_right he,decide_eq_false e]
    cases send <;> rfl

include hf C W in
theorem step (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (send : Bool) (V : Computes r u w) :
    Bit r u (fun x => side send (w x) (OwfCommit.ExchangeGrammar.next I.wire f (n x) (t x))) := by
  apply branch input (HonestImplementationPrimitives.gate input N)
  · let p := Subtype.val (p := fun x => ThresholdParameters.output (n x) 0 < n x)
    exact normalStep hf C W (Poly.restrict input p) (N.restrict p) (P.restrict p)
      send (V.restrict p) (fun i => i.property)
  · let p := Subtype.val (p := fun x => ¬ ThresholdParameters.output (n x) 0 < n x)
    exact fallback (I := I) (f := f) (n := fun i => n (p i)) (Poly.restrict input p)
      (P.restrict p) send (V.restrict p) (fun i => i.property)

include hf C W in
theorem sender (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (V : Computes r u w) :
    Bit r u (fun x => (ExchangeGrammar.rule I.wire f).senderOK (n x) (t x) (w x)) :=
  step hf C W input N P true V

include hf C W in
theorem reply (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (m : X → Word) (V : Computes r u w) :
    Bit r u (fun x => (ExchangeGrammar.rule I.wire f).replyOK (n x) (t x) (m x) (w x)) :=
  step hf C W input N P false V

end

end OwfCommit.HonestImplementationNext
