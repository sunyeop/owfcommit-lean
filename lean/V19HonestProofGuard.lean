import V19HonestProofCodec

/-! Compute the guarded wires, including the deliberately overlong transcript emitted on a shape mismatch. -/
namespace OwfCommit.V19HonestProofGuard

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u w : X → Word} {H : X → Primitives} {F : X → Shape}
    {f : X → FirstTree} {t : X → Tree}

def Blueprint (r : X → ℕ) (u : X → Word) (F : X → Shape) : Prop :=
  ∀ b : Bool, Computes r u (fun x => firstEncode (template b (F x)))

theorem rebase (B : Blueprint r u F) {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun y => r (p y)) v (fun y => u (p y))) :
    Blueprint (fun y => r (p y)) v (fun y => F (p y)) :=
  fun b => U.seq ((B b).restrict p)

theorem match_first (F : Shape) (f : FirstTree) :
    (firstEncode (template false F) == firstEncode (V19HonestProofStamp.first f)) =
    F.validFirst f := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,V19HonestProofStamp.first_iff]
  constructor
  · intro h
    simpa only [TreeOpeningCodec.firstDecode_encode,Option.some.injEq] using congrArg firstDecode h
  · exact congrArg _

theorem match_second (F : Shape) (t : Tree) :
    (firstEncode (template true F) == firstEncode (V19HonestProofStamp.second t)) =
    F.validSecond t := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,V19HonestProofStamp.second_iff]
  constructor
  · intro h
    simpa only [TreeOpeningCodec.firstDecode_encode,Option.some.injEq] using congrArg firstDecode h
  · exact congrArg _

theorem checkFirst (input : Fits r u) (E : Engine r u H) (B : Blueprint r u F)
    (W : Computes r u (fun x => firstEncode (f x))) :
    Bit r u (fun x => (F x).validFirst (f x)) := by
  have M := (V19HonestProofRead.first_view input E W).mark1
  simp only [V19HonestProofView.firstMark,V19HonestProofForest.project] at M
  exact (same input (B false) M).output fun _ => congrArg (fun b => [b]) (match_first ..)

theorem checkSecond (input : Fits r u) (E : Engine r u H) (B : Blueprint r u F)
    (W : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x))))
    (V : Computes r u (fun x => treeEncode (t x))) :
    Bit r u (fun x => (F x).validSecond (t x)) := by
  have M := (V19HonestProofRead.tree_view input E W V).mark2
  exact (same input (B true) M).output fun _ => congrArg (fun b => [b]) (match_second ..)

theorem blanks (input : Fits r u) (N : Computes r u (digits n)) :
    History r u (fun x => List.replicate (n x) ([],[])) := by
  have h := room input N
  have T := singleton h (literal h []) (literal h [])
  apply (histories input N (t := fun _ _ => [([],[])]) T).output
  intro x
  have e : V19RoutineProofGather.gather (fun _ : Fin (n x) => [([],[])] : Fin (n x) → Transcript)
      = List.replicate (n x) ([],[]) := by
    rw [V19RoutineProofGather.flat,← List.map_eq_flatMap,List.map_const',List.length_finRange]
  exact congrArg record e

theorem guard (input : Fits r u) (N : Computes r u (digits n))
    {b : X → Bool} (C : Bit r u b) {v : X → Transcript} (T : History r u v) :
    History r u (fun x => guardedWire (n x) (b x) (v x)) := by
  apply (byBit input C T (blanks input (plus input N (number input 1)))).output
  intro x
  dsimp only
  rw [guardedWire]
  split <;> rfl

theorem first (input : Fits r u) (E : Engine r u H) (B : Blueprint r u F)
    (N : Computes r u (digits n)) (W : Computes r u (fun x => firstEncode (f x))) :
    History r u (fun x => guardedWire (n x) ((F x).validFirst (f x)) (original (f x))) :=
  guard input N (checkFirst input E B W) (V19HonestProofPublic.first input E W).wire

theorem second (input : Fits r u) (E : Engine r u H) (B : Blueprint r u F)
    (N : Computes r u (digits n)) (W : Computes r u (fun x => firstEncode (FirstTree.ofTree (t x))))
    (V : Computes r u (fun x => treeEncode (t x))) :
    History r u (fun x => guardedWire (n x) ((F x).validSecond (t x)) (later (t x))) :=
  guard input N (checkSecond input E B W V) (V19HonestProofPublic.second input E W V).2.2.1

end OwfCommit.V19HonestProofGuard
