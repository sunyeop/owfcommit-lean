import V19HonestProofSlots

/-! Implement every copy, consistency and parity check in the underlying shared verifier. The separate public stop rule is applied later. -/
namespace OwfCommit.V19HonestProofVerify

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
open SharedCommitment (Copies)
open V19HonestProofShares (Sound localRead shareAt consistent batch decision)
open V19HonestProofSetup (Ready)
open V19HonestProofPrograms (Calendar)
open V19HonestProofSlots (slot position start)
open V19HonestProofShort (bit_eq)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

include hf C W in
theorem entry (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Bit r u (fun x => consistent M (n x) (t x) (guess ((M).count (n x)) (w x)) (j x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := V19HonestProofSlots.history M (j := j) input T cal.span J
  have witness := field input V J
  have approval := V19HonestProofLocal.accepts input D L witness
  have pos := V19HonestProofSlots.position M (j := j) input cal.repetitions J
  have representative := V19HonestProofSlots.share M
    (i := fun x => ((M).pair (n x) (j x)).1) input V cal.repetitions pos
  exact both input approval (bit_eq input (V19HonestProofPeek.at_head input witness) representative)

include hf C W in
theorem repeated (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) (normal : ∀ x, V19Parameters.output (n x) 0 < n x) :
    Bit r u (fun x => batch M (n x) (t x) (b x) (guess ((M).count (n x)) (w x))) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have G := plus input cal.components (number input 1)
  have shares := V19HonestProofSlots.shares M (n := n) input V cal.repetitions G
  have parityCheck := bit_eq input (parityBits input shares) B
  let k := fun x => (M).count (n x)
  let p := fun i : Range k => i.1
  have h := room input cal.count
  have orig := V19RoutineProofPair.tail h
  have E := entry hf C W (n := fun i => n (p i)) (j := fun i => i.2)
    h (lift input cal.count N) (orig.seq (T.restrict p)) (orig.seq (V.restrict p))
    (fun i => normal (p i)) (V19CircuitProofTable.index input cal.count)
  exact both input parityCheck (every input cal.count
    (b := fun x => consistent M (n x) (t x) (guess (k x) (w x))) E)

include hf C W in
theorem regular (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) (normal : ∀ x, V19Parameters.output (n x) 0 < n x) :
    Bit r u (fun x => (M).protocol.verify (n x) (t x) (b x) (w x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have full := natEq input (sizeOfTrace input T) (times input cal.count cal.span)
  have frames := same input V (V19RoutineProofRecords.reconstruct input cal.count V)
  have check := repeated hf C W input N T V B normal
  apply (both input (both input full frames) check).output
  intro x
  exact congrArg (fun z => [z]) (V19HonestProofShares.normal _ _ _ _
    (V19HonestProofSlots.sound A _) ((V19Grid.normal_iff I.wire f _).mpr (normal x)) _).symm

theorem exceptional (input : Fits r u) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) (bad : ∀ x, ¬ V19Parameters.output (n x) 0 < n x) :
    Bit r u (fun x => (M).protocol.verify (n x) (t x) (b x) (w x)) := by
  have eq := V19RoutineProofHistory.equal input T (singleton input B (literal input []))
  have E := both input eq (same input V (literal input []))
  apply E.output
  intro x
  have mode : (M).normal (n x) = false := Bool.eq_false_iff.mpr
    (fun a => bad x ((V19Grid.normal_iff I.wire f _).mp a))
  exact congrArg (fun z => [z]) ((Bool.eq_iff_iff.mpr
    (by simp only [decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq])).trans
    (V19HonestProofShares.direct _ _ _ _ mode _).symm)

include hf C W in
theorem verify (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) :
    Bit r u (fun x => (M).protocol.verify (n x) (t x) (b x) (w x)) := by
  apply branch input (V19HonestProofPrimitives.gate input N)
  · let p := Subtype.val (p := fun x => V19Parameters.output (n x) 0 < n x)
    exact regular hf C W (Poly.restrict input p) (N.restrict p) (T.restrict p)
      (V.restrict p) (B.restrict p) (fun i => i.property)
  · let p := Subtype.val (p := fun x => ¬ V19Parameters.output (n x) 0 < n x)
    exact exceptional (I := I) (f := f) (n := fun i => n (p i)) (Poly.restrict input p)
      (T.restrict p) (V.restrict p) (B.restrict p) (fun i => i.property)

end OwfCommit.V19HonestProofVerify
