import V19HonestProofLayout
import V19HonestProofKeys

/-! Access either receiver phase at any transcript length by reading consecutive private segments and decoding a single public frame. -/
namespace OwfCommit.V19HonestProofReplies

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute V19HonestProofGrid
open V19HonestProofMeasure (grid repeats measure exchanges)
open V19PublicKey V19IndexedWireHash
open V19RoutineProofSum (floor)
open NativeHonestTree (NodeSpec Shape)
open V19HonestProofDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open V19HonestProofNode (Node)
open V19HonestProofSpec (pick Spec row)
open V19HonestProofStamp (template)
open V19RoutineProofGather (gather)
open TreeOpeningCodec (unary firstEncode)
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
open V19HonestProofRegular (layer datum makeTop)
open V19HonestProofGuard (Blueprint)
open V19HonestProofCodec (Canonical)
open V19HonestProofRegular (copies copies_len multiplication)
open V19HonestProofBlueprint (selected)
open V19HonestProofCases (Some Bit byTest defaultCase bindFlag flag yes no)
open V19RoutineProofPredicate
open V19RoutineProofGather (same)
open V19RoutineProofSequence (Data chunk serial total)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
open V19Abort (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofSweep (Event sweep surround attach level Available)
open V19HonestProofPrograms (Calendar)
open V19HonestProofTraverse (Traversal Emit)
open V19HonestProofOrder (emit Supply)
open V19HonestProofPeek (single)
open V19RoutineProofHistory (History sizeOfTrace headPart tailPart)
open V19HonestProofSetup (Ready)
open V19HonestProofHeaders (Widths Fields)
open V19Abort (openingGate)
open V19CircuitProofTable (index)
open V19RoutineProofSegments (span segments segments_append span_append)
open NativeHonestTree (rowReplies RowTape fixedReply TwoPhaseTape Job)
open NativeTape.Reader (rowTape insertRows insertedRows repliesTo)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open GraphWire (frame)
open V19HonestProofRules (challenges)
open V19RoutineProofScan (wrap field)
open V19HonestProofPlan (SpecRow Plan rows plan rowCount answer generate row_cost plan_cost generated)
open V19RoutineProofSequence (chunk_cons)
open V19StackProofUnary (ones)
open V19HonestProofLayout (code)
open V19RoutineProofScan (skip)
open V19RoutineProofFrame (value)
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
  rw [V19RoutineProofSequence.skip_drop,← List.head?_drop]
  cases messages.drop j with
  | nil => rfl
  | cons w v => rw [chunk_cons,V19RoutineProofScan.left]; rfl

theorem first_eq (F : Shape) (no : F.ids.Nodup) (r : Bits (Reader.receiver F).width)
    (t : Transcript) (w : Message) :
    response F (List.ofFn r) false t =
      fixedReply (repliesTo ((Reader.receiver F).read r).1 (firstJobs F)) t w := by
  let a := splitTape (firstWidth F) (Reader.table (secondOrder F)).width r
  have e : List.ofFn r = List.ofFn a.1 ++ List.ofFn a.2 := V19HashProofValid.parts _
  change value (skip (generate (plan (firstJobs F)) (List.ofFn r)) t.length) = _
  erw [e,generated (firstJobs F) (V19HonestProofKeys.keys F no).1 a.1 (List.ofFn a.2),at_reply]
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
  have H := generated _ (V19HonestProofKeys.keys F no).2 a.2 []
  rw [List.append_nil] at H
  rw [e,H,at_reply]
  rfl

variable {X : Type} {r : X → ℕ} {u w : X → Word} {F : X → Shape} {t : X → Transcript}
    {l : X → Plan} {z : X → SpecRow}

theorem extract (input : Fits r u) (Z : Computes r u (fun x => code (z x))) :
    Computes r u (digits fun x => (z x).1) ∧ Computes r u (digits fun x => (z x).2) := by
  have h := fits_of_computes Z input
  exact ⟨Z.seq (V19RoutineProofPair.head (a := fun x => (z x).1) (v := digits fun x => (z x).2) h),
    Z.seq (V19RoutineProofPair.tail (a := fun x => (z x).1) (v := digits fun x => (z x).2) h)⟩

theorem widthCode : V19RoutineProofSegments.Widths r u (fun _ => code) (fun _ => rowCount) := by
  constructor
  intro Y p v a h _ A
  exact (extract (z := a) h A).2

theorem build (input : Fits r u) (L : Data r u (fun _ => code) l) (W : Computes r u w) :
    Computes r u (fun x => generate (l x) (w x)) := by
  apply V19RoutineProofSegments.read (g := fun _ => answer) input L widthCode W
  intro Y p v b a h _ A B
  have K := (extract (z := a) h A).1
  exact cat h (wrap h (V19HonestProofRow.construct h K B)) (literal h (frame []))

theorem boundary (input : Fits r u) (D : Traversal r u F) :
    Computes r u (digits fun x => firstWidth (F x)) :=
  numEq (V19RoutineProofSegments.count input (V19HonestProofLayout.first input D) widthCode)
    (fun _ => plan_cost ..)

theorem reply (input : Fits r u) (D : Traversal r u F) (W : Computes r u w)
    (b : Bool) (P : History r u t) :
    Computes r u (fun x => response (F x) (w x) b (t x)) := by
  have J := sizeOfTrace input P
  cases b
  · exact field input (build input (V19HonestProofLayout.first input D) W) J
  · exact field input (build input (V19HonestProofLayout.second input D)
      (drop input W (boundary input D))) J

end

end OwfCommit.V19HonestProofReplies
