import V19HonestProofBudget

/-! Every valid prefix admits the same polynomial upper bound for serialized traffic. -/
namespace OwfCommit.V19HonestProofTraffic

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
open V19HonestProofRuleBudget (Small phaseSize line guard)
open V19HonestProofCopyBudget (limit)
open V19HonestProofPayload (unitSize cap)
open V19HonestProofOrder (emit Supply)
open V19HonestProofTraverse (Traversal)
open V19Abort (copyFormat shapeAt)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19Abort.next OwfCommit.V19Abort.localNext
  OwfCommit.V19Abort.reject OwfCommit.V19Abort.direct from V19Abort

def Width (R : PublicStop.Rule) (n B : ℕ) : Prop :=
  ∀ t, (∀ w, R.senderOK n t w = true → w.length ≤ B) ∧
    (∀ v w, R.replyOK n t v w = true → w.length ≤ B)

theorem raise {B K : ℕ} {e : V19Abort.ExchangeRule} (h : Small B e) (le : B ≤ K) :
    Small K e :=
  ⟨fun w hw => (h.sender w hw).trans le,fun w hw => (h.reply w hw).trans le⟩

theorem bodySize {R : PublicStop.Rule} {n B : ℕ} (D : Width R n B)
    {t a : Transcript} (ok : R.scan n a t = true) :
    (body t).length ≤ t.length*(4*B+2) := by
  induction t generalizing a with
  | nil => simp [V19RoutineProofTrace.body_nil]
  | cons e t ih =>
    obtain ⟨m,r⟩ := e
    rw [PublicStop.Rule.scan,Bool.and_eq_true,Bool.and_eq_true] at ok
    have M := (D a).1 _ ok.1.1
    have K := (D a).2 _ _ ok.1.2
    have L := ih ok.2
    simp only [V19RoutineProofTrace.body_cons,List.length_append,GraphWire.frame_length,
      List.length_cons]
    rw [Nat.succ_mul t.length]
    omega

theorem traceSize {R : PublicStop.Rule} {n B k : ℕ} (D : Width R n B)
    {t : Transcript} (ok : R.valid n t = true) (len : t.length ≤ k) :
    (record t).length ≤ k*(4*B+3)+1 := by
  rw [V19RoutineProofGather.size_record]
  have A := bodySize D (a := []) (t := t) ok
  have L := Nat.mul_le_mul_right (4*B+3) len
  rw [show 4*B+3 = (4*B+2)+1 by omega] at L ⊢
  rw [Nat.mul_succ] at L
  omega

set_option maxRecDepth 2300


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => V19Abort.rule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

attribute [local irreducible] V19Grid.schedule

include hf C W in
theorem limits : ∃ B : ℕ → ℕ, Poly id B ∧ ∀ n, Width R n (B n) := by
  obtain ⟨c,k,L⟩ := V19HonestProofBudget.uniform hf C W
  let B := fun n => c*(n+1)^k+1
  have poly : Poly id B := (show Poly id (fun n => c*(n+1)^k) from ⟨c,k,fun _ => le_rfl⟩).add
    (const _ 1)
  refine ⟨B,poly,?_⟩
  intro n t
  have E : Small (B n) (OwfCommit.V19Abort.next I.wire f n t) := by
    unfold OwfCommit.V19Abort.next
    split
    · rename_i h
      dsimp only
      split
      · rename_i hi
        let i : Fin ((M).count n) := ⟨t.length / (M).span n,hi⟩
        let j := (M).pair n i
        have grammar := V19Abort.grammarAt I.wire f n h j.1 j.2
        have C₀ := V19HonestProofCodec.scheduled I.wire f n h j.1 j.2
        have D := V19HonestProofCopyBudget.copy ((A).setup n) C₀ grammar.1.1
          ((M).readCopy n t i)
        exact raise D ((L n h i).trans (Nat.le_succ _))
      · exact V19HonestProofRuleBudget.reject _
    · split
      · exact ⟨V19HonestProofRuleBudget.size (show 1 ≤ B n by unfold B; omega),
          V19HonestProofRuleBudget.empty⟩
      · exact V19HonestProofRuleBudget.reject _
  exact ⟨E.sender,fun _ => E.reply⟩

end OwfCommit.V19HonestProofTraffic
