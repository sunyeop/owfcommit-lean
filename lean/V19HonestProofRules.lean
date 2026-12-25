import V19HonestProofOrder
import V19HonestProofPeek
import V19HonestProofRow

/-! Generate the test at every chronological pivot and answer, for either direction of the exchange. -/
namespace OwfCommit.V19HonestProofRules

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def side (send : Bool) (w : Word) (q : ExchangeRule) :=
  if send then q.senderOK w else q.replyOK w

def row (send : Bool) (w : Word) (p k : ℕ) : Word :=
  if send then [w.isEmpty,w.length == 1] else [(decodeRow k p w).isSome,w.isEmpty]

theorem rows_eq (send : Bool) (w : Word) (m k p : ℕ) :
    (rowRules m k p).map (side send w) =
      gather (fun i : Fin m => row send w (p+i.val) (k+(m-(i.val+1)))) := by
  induction m generalizing p with
  | zero => simp [rowRules,gather]
  | succ m ih =>
    rw [rowRules,List.map_cons,List.map_cons,ih,gather,gather,List.ofFn_succ,List.flatten_cons]
    have e : (fun i : Fin m => row send w (p+1+i.val) (k+(m-(i.val+1)))) =
        (fun i : Fin m => row send w (p+i.succ.val) (k+(m+1-(i.succ.val+1)))) := by
      funext i
      dsimp only [Fin.val_succ]
      congr 1 <;> omega
    rw [e]
    cases send <;> simp [row,side]

def block (send : Bool) (w : Word) (N : NodeSpec) :=
  (rowRules N.challenges N.outputWidth 0).map (side send w)

theorem phase_eq (send : Bool) (w : Word) (J : Jobs) :
    (phaseRules J).map (side send w) = emit (block send w) J := by
  simp [phaseRules,emit,block,List.map_flatMap]

variable {X : Type} {r a k : X → ℕ} {u w : X → Word} {N : X → NodeSpec}

theorem size_flag (input : Fits r u) (W : Computes r u w) (K : Computes r u (digits k)) :
    Bit r u (fun x => (w x).length == k x) := by
  apply (natEq input (len input W) K).output
  intro x
  exact congrArg (fun z => [z]) (Bool.eq_iff_iff.mpr (by simp))

theorem pivot (input : Fits r u) (send : Bool) (W : Computes r u w)
    (A : Computes r u (digits a)) (K : Computes r u (digits k)) :
    Computes r u (fun x => row send (w x) (a x) (k x)) := by
  have empty := V19HonestProofPeek.if_empty input W
  cases send
  · exact cat input (V19HonestProofRow.valid input A K W) empty
  · exact cat input empty (size_flag input W (number input 1))

theorem challenges (input : Fits r u) (D : Spec r u N) :
    Computes r u (digits fun x => (N x).challenges) :=
  minus input (times input (number input 7) D.input) D.output

theorem rows (input : Fits r u) (send : Bool) (W : Computes r u w)
    (D : Spec r u N) : Computes r u (fun x => block send (w x) (N x)) := by
  have M := challenges input D
  let m := fun x => (N x).challenges
  let p := fun i : Range m => i.1
  have h := room input M
  have J := V19CircuitProofTable.index input M
  have V := (V19RoutineProofPair.tail h).seq (W.restrict p)
  have K := plus h (lift input M D.output) (minus h (lift input M M) (plus h J (number h 1)))
  have B := pivot h send V (plus h (number h 0) J) K
  have L := V19RoutineProofGather.words input M
    (w := fun x i => row send (w x) (0+i.val) ((N x).outputWidth+(m x-(i.val+1)))) B
  exact L.output (fun _ => (rows_eq ..).symm)

theorem provide (send : Bool) (W : Computes r u w) :
    Supply r u (fun x => block send (w x)) := by
  intro Y p v P h V D
  exact rows h send (V.seq (W.restrict p)) D

end OwfCommit.V19HonestProofRules
