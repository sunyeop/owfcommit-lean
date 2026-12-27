import OwfCommit.Protocol.HonestImplementation.Budget

/-! Every valid prefix admits the same polynomial upper bound for serialized traffic. -/
namespace OwfCommit.HonestImplementationTraffic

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
open HonestImplementationRuleBudget (Small phaseSize line guard)
open HonestImplementationCopyBudget (limit)
open HonestImplementationPayload (unitSize cap)
open HonestImplementationOrder (emit Supply)
open HonestImplementationTraverse (Traversal)
open ExchangeGrammar (copyFormat shapeAt)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.ExchangeGrammar.next OwfCommit.ExchangeGrammar.localNext
  OwfCommit.ExchangeGrammar.reject OwfCommit.ExchangeGrammar.direct from OwfCommit.Trees.ExchangeGrammar

def Width (R : PublicStop.Rule) (n B : ℕ) : Prop :=
  ∀ t, (∀ w, R.senderOK n t w = true → w.length ≤ B) ∧
    (∀ v w, R.replyOK n t v w = true → w.length ≤ B)

theorem raise {B K : ℕ} {e : ExchangeGrammar.ExchangeRule} (h : Small B e) (le : B ≤ K) :
    Small K e :=
  ⟨fun w hw => (h.sender w hw).trans le,fun w hw => (h.reply w hw).trans le⟩

theorem bodySize {R : PublicStop.Rule} {n B : ℕ} (D : Width R n B)
    {t a : Transcript} (ok : R.scan n a t = true) :
    (body t).length ≤ t.length*(4*B+2) := by
  induction t generalizing a with
  | nil => simp [WordAlgorithmTrace.body_nil]
  | cons e t ih =>
    obtain ⟨m,r⟩ := e
    rw [PublicStop.Rule.scan,Bool.and_eq_true,Bool.and_eq_true] at ok
    have M := (D a).1 _ ok.1.1
    have K := (D a).2 _ _ ok.1.2
    have L := ih ok.2
    simp only [WordAlgorithmTrace.body_cons,List.length_append,GraphWire.frame_length,
      List.length_cons]
    rw [Nat.succ_mul t.length]
    omega

theorem traceSize {R : PublicStop.Rule} {n B k : ℕ} (D : Width R n B)
    {t : Transcript} (ok : R.valid n t = true) (len : t.length ≤ k) :
    (record t).length ≤ k*(4*B+3)+1 := by
  rw [WordAlgorithmGather.size_record]
  have A := bodySize D (a := []) (t := t) ok
  have L := Nat.mul_le_mul_right (4*B+3) len
  rw [show 4*B+3 = (4*B+2)+1 by omega] at L ⊢
  rw [Nat.mul_succ] at L
  omega

set_option maxRecDepth 2300


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

attribute [local irreducible] ProtocolGrid.schedule

include hf C W in
theorem limits : ∃ B : ℕ → ℕ, Poly id B ∧ ∀ n, Width R n (B n) := by
  obtain ⟨c,k,L⟩ := HonestImplementationBudget.uniform hf C W
  let B := fun n => c*(n+1)^k+1
  have poly : Poly id B := (show Poly id (fun n => c*(n+1)^k) from ⟨c,k,fun _ => le_rfl⟩).add
    (const _ 1)
  refine ⟨B,poly,?_⟩
  intro n t
  have E : Small (B n) (OwfCommit.ExchangeGrammar.next I.wire f n t) := by
    unfold OwfCommit.ExchangeGrammar.next
    split
    · rename_i h
      dsimp only
      split
      · rename_i hi
        let i : Fin ((M).count n) := ⟨t.length / (M).span n,hi⟩
        let j := (M).pair n i
        have grammar := ExchangeGrammar.grammarAt I.wire f n h j.1 j.2
        have C₀ := HonestImplementationCodec.scheduled I.wire f n h j.1 j.2
        have D := HonestImplementationCopyBudget.copy ((A).setup n) C₀ grammar.1.1
          ((M).readCopy n t i)
        exact raise D ((L n h i).trans (Nat.le_succ _))
      · exact HonestImplementationRuleBudget.reject _
    · split
      · exact ⟨HonestImplementationRuleBudget.size (show 1 ≤ B n by unfold B; omega),
          HonestImplementationRuleBudget.empty⟩
      · exact HonestImplementationRuleBudget.reject _
  exact ⟨E.sender,fun _ => E.reply⟩

end OwfCommit.HonestImplementationTraffic
