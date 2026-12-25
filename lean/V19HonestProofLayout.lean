import V19HonestProofPlan

/-! Uniform generation of the ordered list of row positions and private suffix lengths. -/
namespace OwfCommit.V19HonestProofLayout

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
open NativeTape.Reader (rowTape insertRows insertedRows repliesTo receiver)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open GraphWire (frame)
open V19HonestProofRules (challenges)
open V19RoutineProofScan (wrap field)
open V19HonestProofPlan (SpecRow Plan rows plan rowCount answer generate row_cost plan_cost generated)
open V19RoutineProofSequence (chunk_cons)
open V19StackProofUnary (ones)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def code (z : SpecRow) := pack z.1 (ones z.2)
def mark (fields : Bool) (z : SpecRow) := if fields then frame (code z) else [true]
def program (fields : Bool) (N : NodeSpec) :=
  (rows N.challenges N.outputWidth 0).flatMap (mark fields)

theorem count (l : Plan) : l.flatMap (mark false) = ones l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,ih,List.length_cons,ones,ones,List.replicate_succ]
    rfl

theorem body_eq (l : Plan) : l.flatMap (mark true) = chunk code l := rfl

theorem plan_eq (b : Bool) (l : Jobs) : emit (program b) l = (plan l).flatMap (mark b) := by
  rw [emit,plan,List.flatMap_assoc]
  rfl

theorem expand (m k p : ℕ) (b : Bool) :
    (rows m k p).flatMap (mark b) =
      gather (fun i : Fin m => mark b (p+i.val,k+(m-(i.val+1)))) := by
  induction m generalizing p with
  | zero => simp [rows,gather]
  | succ m ih =>
    rw [rows,List.flatMap_cons,ih,gather,gather,List.ofFn_succ,List.flatten_cons]
    have e : (fun i : Fin m => mark b (p+1+i.val,k+(m-(i.val+1)))) =
        (fun i : Fin m => mark b (p+i.succ.val,k+(m+1-(i.succ.val+1)))) := by
      funext i
      dsimp only [Fin.val_succ]
      congr 2 <;> omega
    rw [e]
    simp

variable {X : Type} {r a k : X → ℕ} {u : X → Word} {N : X → NodeSpec} {F : X → Shape}
    {l : X → Jobs}

theorem entry (input : Fits r u) (b : Bool) (A : Computes r u (digits a))
    (K : Computes r u (digits k)) :
    Computes r u (fun x => mark b (a x,k x)) := by
  cases b
  · exact literal input [true]
  · exact wrap input (V19RoutineProofPair.mk input A K)

theorem node (input : Fits r u) (b : Bool) (D : Spec r u N) :
    Computes r u (fun x => program b (N x)) := by
  have M := challenges input D
  let m := fun x => (N x).challenges
  have h := room input M
  have J := V19CircuitProofTable.index input M
  have K := plus h (lift input M D.output) (minus h (lift input M M) (plus h J (number h 1)))
  have B := entry h b (plus h (number h 0) J) K
  have L := V19RoutineProofGather.words input M
    (w := fun x i => mark b (0+i.val,(N x).outputWidth+(m x-(i.val+1)))) B
  exact L.output (fun _ => (expand ..).symm)

theorem supply (b : Bool) : Supply r u (fun _ => program b) := by
  intro Y p v P h _ D
  exact node h b D

theorem build (input : Fits r u)
    (B : ∀ b, Computes r u (fun x => emit (program b) (l x))) :
    Data r u (fun _ => code) (fun x => plan (l x)) := by
  have L : Computes r u (digits fun x => (plan (l x)).length) :=
    (B false).output fun _ => (plan_eq ..).trans (count _)
  exact V19RoutineProofPair.mk input L ((B true).output fun _ => plan_eq ..)

theorem first (input : Fits r u) (D : Traversal r u F) :
    Data r u (fun _ => code) (fun x => plan (firstSources (F x) ++ firstParents (F x))) :=
  build (l := fun x => firstSources (F x) ++ firstParents (F x)) input
    (fun b => V19HonestProofOrder.first (g := fun _ => program b) input D (supply b))

theorem second (input : Fits r u) (D : Traversal r u F) :
    Data r u (fun _ => code) (fun x => plan (secondOrder (F x))) :=
  build (l := fun x => secondOrder (F x)) input
    (fun b => V19HonestProofOrder.later (g := fun _ => program b) input D (supply b))

end OwfCommit.V19HonestProofLayout
