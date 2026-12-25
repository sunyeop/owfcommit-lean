import V19HonestProofFormat
import V19HonestProofVerify

/-! Generate both public stop decisions at any observed prefix, including out-of-range copies and fallback lengths. -/
namespace OwfCommit.V19HonestProofNext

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

open V19HonestProofRules (side size_flag)
open V19HonestProofTraverse (Traversal)
open V19Abort (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19Abort.next
  OwfCommit.V19Abort.localNext
  OwfCommit.V19Abort.reject
  OwfCommit.V19Abort.direct from V19Abort

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)

include hf C W in
theorem localStep (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (send : Bool) (V : Computes r u w) (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Bit r u (fun x => side send (w x) (OwfCommit.V19Abort.localNext I.wire f (n x) (normal x) (j x)
      ((M).readCopy (n x) (t x) (j x)))) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := V19HonestProofSlots.history M (j := j) input P cal.span J
  have pos := V19HonestProofSlots.position M (j := j) input cal.repetitions J
  have B := V19HonestProofTraverse.scheduled (f := f) C W input N normal
    (i := fun x => ((M).pair (n x) (j x)).1) pos
  have K := V19HonestProofFormat.atStep input B D.widths L send V
  cases send
  · exact K
  · exact both input K (V19HonestProofOpeningGate.gate input D L V)

include hf C W in
theorem normalStep (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (send : Bool) (V : Computes r u w) (normal : ∀ x, V19Parameters.output (n x) 0 < n x) :
    Bit r u (fun x => side send (w x) (OwfCommit.V19Abort.next I.wire f (n x) (t x))) := by
  have cal := V19HonestProofPrograms.build f C W input N
  let a := fun x => (t x).length / (M).span (n x)
  let valid := fun x => a x < (M).count (n x)
  have J := V19RoutineProofSum.floor input (sizeOfTrace input P) cal.span
  apply branch input (natLt input J cal.count)
  · let p := Subtype.val (p := valid)
    let j := fun i : Subtype valid => (⟨a (p i),i.property⟩ : Fin ((M).count (n (p i))))
    apply (localStep hf C W (n := fun i => n (p i)) (j := j) (Poly.restrict input p)
      (N.restrict p) (P.restrict p) send (V.restrict p) (fun i => normal (p i)) (J.restrict p)).output
    intro i
    dsimp only [OwfCommit.V19Abort.next]
    rw [dite_eq_left (normal (p i))]
    rw [dite_eq_left i.property]
  · let p := Subtype.val (p := fun x => ¬ valid x)
    apply (no (Poly.restrict input p)).output
    intro i
    dsimp only [OwfCommit.V19Abort.next]
    rw [dite_eq_left (normal (p i))]
    rw [dite_eq_right i.property]
    cases send <;> rfl

theorem fallback (input : Fits r u) (P : History r u t) (send : Bool) (V : Computes r u w)
    (bad : ∀ x, ¬ V19Parameters.output (n x) 0 < n x) :
    Bit r u (fun x => side send (w x) (OwfCommit.V19Abort.next I.wire f (n x) (t x))) := by
  have B : Bit r u (fun x => side send (w x) OwfCommit.V19Abort.direct) := by
    cases send
    · exact V19HonestProofPeek.if_empty input V
    · exact size_flag input V (number input 1)
  have E := natEq input (sizeOfTrace input P) (number input 0)
  apply (both input E B).output
  intro x
  dsimp only [OwfCommit.V19Abort.next]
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
    Bit r u (fun x => side send (w x) (OwfCommit.V19Abort.next I.wire f (n x) (t x))) := by
  apply branch input (V19HonestProofPrimitives.gate input N)
  · let p := Subtype.val (p := fun x => V19Parameters.output (n x) 0 < n x)
    exact normalStep hf C W (Poly.restrict input p) (N.restrict p) (P.restrict p)
      send (V.restrict p) (fun i => i.property)
  · let p := Subtype.val (p := fun x => ¬ V19Parameters.output (n x) 0 < n x)
    exact fallback (I := I) (f := f) (n := fun i => n (p i)) (Poly.restrict input p)
      (P.restrict p) send (V.restrict p) (fun i => i.property)

include hf C W in
theorem sender (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (V : Computes r u w) :
    Bit r u (fun x => (V19Abort.rule I.wire f).senderOK (n x) (t x) (w x)) :=
  step hf C W input N P true V

include hf C W in
theorem reply (input : Fits r u) (N : Computes r u (digits n)) (P : History r u t)
    (m : X → Word) (V : Computes r u w) :
    Bit r u (fun x => (V19Abort.rule I.wire f).replyOK (n x) (t x) (m x) (w x)) :=
  step hf C W input N P false V

end

end OwfCommit.V19HonestProofNext
