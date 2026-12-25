import V19HonestProofLocal
import V19HonestProofShares

/-! Compute the selected slot, its local history, share position and first repetition for a variable public schedule. -/
namespace OwfCommit.V19HonestProofSlots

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    (C : Copies) {j : ∀ x, Fin (C.count (n x))}
    {i : ∀ x, Fin (C.componentsPred (n x)+1)}

theorem sound (A : Schedule) (m : ℕ) : Sound A.copies m :=
  fun _ _ _ _ ok => V19HonestProofDecoder.sound ok

theorem position (input : Fits r u)
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (digits fun x => (C.pair (n x) (j x)).1.val) :=
  V19RoutineProofSum.floor input J R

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
  V19HonestProofPeek.at_head input (field input W (start C (i := i) input R I))

theorem shares (input : Fits r u) (W : Computes r u w)
    (R : Computes r u (digits fun x => C.repetitionsPred (n x)+1))
    (G : Computes r u (digits fun x => C.componentsPred (n x)+1)) :
    Computes r u (fun x => List.ofFn (shareAt C (n x) (guess (C.count (n x)) (w x)))) := by
  apply V19RoutineProofTable.bits input G
  let q := fun i : Range (fun x => C.componentsPred (n x)+1) => i.1
  have h := room input G
  exact share C (n := fun i => n (q i)) (i := fun i => i.2) h
    ((V19RoutineProofPair.tail h).seq (W.restrict q)) (lift input G R) (V19CircuitProofTable.index input G)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

theorem slot
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (code : Code I) (width : WidthCode d) (input : Fits r u) (N : Computes r u (digits n))
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Ready r u (fun x => (A).setup (n x)) (fun x =>
      (A).tree (n x) ((M).pair (n x) (j x)).1 ((M).pair (n x) (j x)).2) := by
  have cal := V19HonestProofPrograms.build f code width input N
  have B := position M (j := j) input cal.repetitions J
  exact V19HonestProofSetup.scheduled hf code width input N normal
    (i := fun x => ((M).pair (n x) (j x)).1) _ B

end OwfCommit.V19HonestProofSlots
