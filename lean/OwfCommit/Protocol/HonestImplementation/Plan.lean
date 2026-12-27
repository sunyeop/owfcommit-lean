import OwfCommit.Machines.WordAlgorithms.Segments
import OwfCommit.Protocol.HonestImplementation.Split
import OwfCommit.Protocol.HonestImplementation.Rules

/-! Flatten a table of independent row readers to consecutive segments of the actual coin tape, with no change to any reply. -/
namespace OwfCommit.HonestImplementationPlan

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
open WordAlgorithmSegments (span segments segments_append span_append)
open NativeHonestTree (rowReplies RowTape fixedReply TwoPhaseTape Job)
open NativeTape.Reader (rowTape insertRows insertedRows repliesTo receiver)
open HonestImplementationSplit (left_eq right_eq prefix_eq)
open GraphWire (frame)
open HonestImplementationRules (challenges)
open WordAlgorithmScan (wrap field)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev SpecRow := ℕ × ℕ
abbrev Plan := List SpecRow

def rows : (m k p : ℕ) → Plan
  | 0, _, _ => []
  | m+1, k, p => (p,k+m) :: rows m k (p+1)

def rowCount (q : SpecRow) : ℕ := q.2

def answer (q : SpecRow) (w : Word) : Word :=
  frame (HonestImplementationRow.form q.1 w) ++ frame []

def generate (p : Plan) (w : Word) := segments rowCount answer p w

def plan (jobs : Jobs) := jobs.flatMap (fun j => rows j.2.challenges j.2.outputWidth 0)

theorem row_cost (m k p : ℕ) :
    span rowCount (rows m k p) = (rowTape m k).width := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    change k+m + span rowCount (rows m k (p+1)) = k+m + (rowTape m k).width
    rw [ih]

theorem plan_cost (jobs : Jobs) :
    span rowCount (plan jobs) = (NativeTape.Reader.table jobs).width := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih =>
    rcases j with ⟨id,N⟩
    change span rowCount (rows N.challenges N.outputWidth 0 ++ plan jobs) =
      (rowTape N.challenges N.outputWidth).width + (NativeTape.Reader.table jobs).width
    rw [span_append,row_cost,ih]

theorem generated_rows (m k p : ℕ) (t : Bits (rowTape m k).width) (w : Word) :
    generate (rows m k p) (List.ofFn t ++ w) =
      chunk id (rowReplies p ((rowTape m k).read t)) := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    let a := splitTape (k+m) (rowTape m k).width t
    have e : List.ofFn t = List.ofFn a.1 ++ List.ofFn a.2 := IndexedHashCircuitValid.parts _
    rw [e,List.append_assoc,rows,generate,segments]
    change answer (p,k+m) ((List.ofFn a.1 ++ (List.ofFn a.2 ++ w)).take (k+m)) ++
      generate (rows m k (p+1)) ((List.ofFn a.1 ++ (List.ofFn a.2 ++ w)).drop (k+m)) =
      chunk id (rowReplies (m := m+1) (k := k) p (a.1,(rowTape m k).read a.2))
    rw [List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn,ih,rowReplies]
    simp [answer,chunk,HonestImplementationRow.form,encodeRow]

theorem tail_rows (jobs : Jobs) (j : ℕ) (N : NodeSpec)
    (rows : Rows N.challenges N.outputWidth) (r : RowTape) (no : j ∉ jobs.map Prod.fst) :
    repliesTo (insertRows j N rows r) jobs = repliesTo r jobs := by
  apply List.flatMap_congr
  intro x hx
  have ne : x.1 ≠ j := fun eq => no (List.mem_map.mpr ⟨x,hx,eq⟩)
  simp [insertRows,ne]

theorem generated (jobs : Jobs) (fresh : (jobs.map Prod.fst).Nodup)
    (t : Bits (NativeTape.Reader.table jobs).width) (w : Word) :
    generate (plan jobs) (List.ofFn t ++ w) =
      chunk id (repliesTo ((NativeTape.Reader.table jobs).read t) jobs) := by
  induction jobs with
  | nil => rfl
  | cons j jobs ih =>
    rcases j with ⟨j,N⟩
    rw [List.map_cons,List.nodup_cons] at fresh
    let h := rowTape N.challenges N.outputWidth
    let z := NativeTape.Reader.table jobs
    let a := splitTape h.width z.width t
    have e : List.ofFn t = List.ofFn a.1 ++ List.ofFn a.2 := IndexedHashCircuitValid.parts _
    let b := h.read a.1
    let rest := z.read a.2
    let all := insertRows j N b rest
    change generate (rows N.challenges N.outputWidth 0 ++ plan jobs) (List.ofFn t ++ w) =
      chunk id (rowReplies 0 (all j N) ++ repliesTo all jobs)
    rw [e,List.append_assoc,generate,segments_append,row_cost,WordAlgorithmSequence.chunk_append]
    change generate (rows N.challenges N.outputWidth 0) (List.ofFn a.1 ++ (List.ofFn a.2 ++ w)) ++
      generate (plan jobs) ((List.ofFn a.1 ++ (List.ofFn a.2 ++ w)).drop h.width) = _
    rw [List.drop_left' List.length_ofFn,generated_rows,ih fresh.2]
    unfold all
    rw [insertedRows,tail_rows _ _ _ _ _ fresh.1]

end OwfCommit.HonestImplementationPlan
