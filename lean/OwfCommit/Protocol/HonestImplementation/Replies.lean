import OwfCommit.Protocol.HonestImplementation.Layout
import OwfCommit.Protocol.HonestImplementation.Keys

/-! Access either receiver phase at any transcript length by reading consecutive private segments and decoding a single public frame. -/
namespace OwfCommit.HonestImplementationReplies

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open ThresholdParameters HonestImplementationSeeds
open HonestImplementationMaximum (usage maxSender)
open HonestImplementationCalendar (rowBits exchange coins charge line phase)
open HonestImplementationCompute HonestImplementationGrid
open HonestImplementationMeasure (grid repeats measure exchanges)
open PublicHashKey IndexedWireHash
open WordAlgorithmSum (floor)
open NativeHonestTree (NodeSpec Shape)
open HonestImplementationDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open HonestImplementationNode (Node)
open HonestImplementationSpec (pick Spec row)
open HonestImplementationStamp (template)
open WordAlgorithmGather (gather)
open TreeOpeningCodec (unary firstEncode)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open HonestImplementationRegular (layer datum makeTop)
open HonestImplementationGuard (Blueprint)
open HonestImplementationCodec (Canonical)
open HonestImplementationRegular (copies copies_len multiplication)
open HonestImplementationBlueprint (selected)
open HonestImplementationCases (Some Bit byTest defaultCase bindFlag flag yes no)
open WordAlgorithmPredicate
open WordAlgorithmGather (same)
open WordAlgorithmSequence (Data chunk serial total)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
open ExchangeGrammar (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationSweep (Event sweep surround attach level Available)
open HonestImplementationPrograms (Calendar)
open HonestImplementationTraverse (Traversal Emit)
open HonestImplementationOrder (emit Supply)
open HonestImplementationPeek (single)
open WordAlgorithmHistory (History sizeOfTrace headPart tailPart)
open HonestImplementationSetup (Ready)
open HonestImplementationHeaders (Widths Fields)
open ExchangeGrammar (openingGate)
open GateArithmeticTable (index)
open WordAlgorithmSegments (span segments segments_append span_append)
open NativeHonestTree (rowReplies RowTape fixedReply TwoPhaseTape Job)
open NativeTape.Reader (rowTape insertRows insertedRows repliesTo)
open HonestImplementationSplit (left_eq right_eq prefix_eq)
open GraphWire (frame)
open HonestImplementationRules (challenges)
open WordAlgorithmScan (wrap field)
open HonestImplementationPlan (SpecRow Plan rows plan rowCount answer generate row_cost plan_cost generated)
open WordAlgorithmSequence (chunk_cons)
open StackProgramUnary (ones)
open HonestImplementationLayout (code)
open WordAlgorithmScan (skip)
open WordAlgorithmFrame (value)
open NativeTape (Reader)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def firstJobs (F : Shape) := firstSources F ++ firstParents F
def firstWidth (F : Shape) := (Reader.table (firstJobs F)).width

def response (F : Shape) (w : Word) (second : Bool) (t : Transcript) :=
  let messages := if second then generate (plan (secondOrder F)) (w.drop (firstWidth F))
    else generate (plan (firstJobs F)) w
  value (skip messages t.length)

theorem at_reply (messages : List Message) (j : ℕ) :
    value (skip (chunk id messages) j) = messages[j]?.getD [] := by
  rw [WordAlgorithmSequence.skip_drop,← List.head?_drop]
  cases messages.drop j with
  | nil => rfl
  | cons w v => rw [chunk_cons,WordAlgorithmScan.left]; rfl

theorem first_eq (F : Shape) (no : F.ids.Nodup) (r : Bits (Reader.receiver F).width)
    (t : Transcript) (w : Message) :
    response F (List.ofFn r) false t =
      fixedReply (repliesTo ((Reader.receiver F).read r).1 (firstJobs F)) t w := by
  let a := splitTape (firstWidth F) (Reader.table (secondOrder F)).width r
  have e : List.ofFn r = List.ofFn a.1 ++ List.ofFn a.2 := IndexedHashCircuitValid.parts _
  change value (skip (generate (plan (firstJobs F)) (List.ofFn r)) t.length) = _
  erw [e,generated (firstJobs F) (HonestImplementationKeys.keys F no).1 a.1 (List.ofFn a.2),at_reply]
  rfl

theorem second_eq (F : Shape) (no : F.ids.Nodup) (r : Bits (Reader.receiver F).width)
    (t : Transcript) (w : Message) :
    response F (List.ofFn r) true t =
      fixedReply (repliesTo ((Reader.receiver F).read r).2 (secondOrder F)) t w := by
  let a := splitTape (firstWidth F) (Reader.table (secondOrder F)).width r
  have e : (List.ofFn r).drop (firstWidth F) = List.ofFn a.2 :=
    right_eq (a := firstWidth F) (b := (Reader.table (secondOrder F)).width) _
  change value (skip (generate (plan (secondOrder F)) ((List.ofFn r).drop (firstWidth F)))
    t.length) = _
  have H := generated _ (HonestImplementationKeys.keys F no).2 a.2 []
  rw [List.append_nil] at H
  rw [e,H,at_reply]
  rfl

variable {X : Type} {r : X → ℕ} {u w : X → Word} {F : X → Shape} {t : X → Transcript}
    {l : X → Plan} {z : X → SpecRow}

theorem extract (input : Fits r u) (Z : Computes r u (fun x => code (z x))) :
    Computes r u (digits fun x => (z x).1) ∧ Computes r u (digits fun x => (z x).2) := by
  have h := fits_of_computes Z input
  exact ⟨Z.seq (WordAlgorithmPair.head (a := fun x => (z x).1) (v := digits fun x => (z x).2) h),
    Z.seq (WordAlgorithmPair.tail (a := fun x => (z x).1) (v := digits fun x => (z x).2) h)⟩

theorem widthCode : WordAlgorithmSegments.Widths r u (fun _ => code) (fun _ => rowCount) := by
  constructor
  intro Y p v a h _ A
  exact (extract (z := a) h A).2

theorem build (input : Fits r u) (L : Data r u (fun _ => code) l) (W : Computes r u w) :
    Computes r u (fun x => generate (l x) (w x)) := by
  apply WordAlgorithmSegments.read (g := fun _ => answer) input L widthCode W
  intro Y p v b a h _ A B
  have K := (extract (z := a) h A).1
  exact cat h (wrap h (HonestImplementationRow.construct h K B)) (literal h (frame []))

theorem boundary (input : Fits r u) (D : Traversal r u F) :
    Computes r u (digits fun x => firstWidth (F x)) :=
  numEq (WordAlgorithmSegments.count input (HonestImplementationLayout.first input D) widthCode)
    (fun _ => plan_cost ..)

theorem reply (input : Fits r u) (D : Traversal r u F) (W : Computes r u w)
    (b : Bool) (P : History r u t) :
    Computes r u (fun x => response (F x) (w x) b (t x)) := by
  have J := sizeOfTrace input P
  cases b
  · exact field input (build input (HonestImplementationLayout.first input D) W) J
  · exact field input (build input (HonestImplementationLayout.second input D)
      (drop input W (boundary input D))) J

end

end OwfCommit.HonestImplementationReplies
