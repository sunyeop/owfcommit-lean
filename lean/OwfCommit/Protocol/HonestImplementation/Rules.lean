import OwfCommit.Protocol.HonestImplementation.Order
import OwfCommit.Protocol.HonestImplementation.Peek
import OwfCommit.Protocol.HonestImplementation.Row

/-! Generate the test at every chronological pivot and answer, for either direction of the exchange. -/
namespace OwfCommit.HonestImplementationRules

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open ThresholdParameters HonestImplementationLevels HonestImplementationSeeds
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
  have empty := HonestImplementationPeek.if_empty input W
  cases send
  · exact cat input (HonestImplementationRow.valid input A K W) empty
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
  have J := GateArithmeticTable.index input M
  have V := (WordAlgorithmPair.tail h).seq (W.restrict p)
  have K := plus h (lift input M D.output) (minus h (lift input M M) (plus h J (number h 1)))
  have B := pivot h send V (plus h (number h 0) J) K
  have L := WordAlgorithmGather.words input M
    (w := fun x i => row send (w x) (0+i.val) ((N x).outputWidth+(m x-(i.val+1)))) B
  exact L.output (fun _ => (rows_eq ..).symm)

theorem provide (send : Bool) (W : Computes r u w) :
    Supply r u (fun x => block send (w x)) := by
  intro Y p v P h V D
  exact rows h send (V.seq (W.restrict p)) D

end OwfCommit.HonestImplementationRules
