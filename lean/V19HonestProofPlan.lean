import V19RoutineProofSegments
import V19HonestProofSplit
import V19HonestProofRules

/-! Flatten a table of independent row readers to consecutive segments of the actual coin tape, with no change to any reply. -/
namespace OwfCommit.V19HonestProofPlan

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
open V19RoutineProofSegments (span segments segments_append span_append)
open NativeHonestTree (rowReplies RowTape fixedReply TwoPhaseTape Job)
open NativeTape.Reader (rowTape insertRows insertedRows repliesTo receiver)
open V19HonestProofSplit (left_eq right_eq prefix_eq)
open GraphWire (frame)
open V19HonestProofRules (challenges)
open V19RoutineProofScan (wrap field)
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
  frame (V19HonestProofRow.form q.1 w) ++ frame []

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
    have e : List.ofFn t = List.ofFn a.1 ++ List.ofFn a.2 := V19HashProofValid.parts _
    rw [e,List.append_assoc,rows,generate,segments]
    change answer (p,k+m) ((List.ofFn a.1 ++ (List.ofFn a.2 ++ w)).take (k+m)) ++
      generate (rows m k (p+1)) ((List.ofFn a.1 ++ (List.ofFn a.2 ++ w)).drop (k+m)) =
      chunk id (rowReplies (m := m+1) (k := k) p (a.1,(rowTape m k).read a.2))
    rw [List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn,ih,rowReplies]
    simp [answer,chunk,V19HonestProofRow.form,encodeRow]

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
    have e : List.ofFn t = List.ofFn a.1 ++ List.ofFn a.2 := V19HashProofValid.parts _
    let b := h.read a.1
    let rest := z.read a.2
    let all := insertRows j N b rest
    change generate (rows N.challenges N.outputWidth 0 ++ plan jobs) (List.ofFn t ++ w) =
      chunk id (rowReplies 0 (all j N) ++ repliesTo all jobs)
    rw [e,List.append_assoc,generate,segments_append,row_cost,V19RoutineProofSequence.chunk_append]
    change generate (rows N.challenges N.outputWidth 0) (List.ofFn a.1 ++ (List.ofFn a.2 ++ w)) ++
      generate (plan jobs) ((List.ofFn a.1 ++ (List.ofFn a.2 ++ w)).drop h.width) = _
    rw [List.drop_left' List.length_ofFn,generated_rows,ih fresh.2]
    unfold all
    rw [insertedRows,tail_rows _ _ _ _ _ fresh.1]

end OwfCommit.V19HonestProofPlan
