import V19HonestProofImages

/-! Record exactly the data used by the shape guards. The data include the success of the row decoder, independently of the label value. -/
namespace OwfCommit.V19HonestProofStamp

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
open V19HonestProofToeplitz (asBits view)
open V19RoutineProofFold (fold)
open V19HonestProofPrimitives (Ops)
open TreeOpeningCodec (unary transcript firstEncode treeEncode)
open V19RoutineProofScan (prefixLen)
open V19HonestProofPrefix
open V19HonestProofNode (Node count trimWord)
open V19RoutineProofArray (front)
open V19HonestProofCursor (Cursor code left right ltail rtail tag arity run execute merge beginAt forest sub)
open V19HonestProofForest (nodes)
open V19RoutineProofGather (gather histories every same)
open NativeHonestTree (expand secondRecords TwoPhaseTape)
open V19HonestProofForest (blank)
open NativeHonestTree (NodeSpec Shape)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def mark (i h o s c : ℕ) (ok : Bool) : NodeRecord :=
  ⟨[],pack h (pack o (pack s (pack c [ok]))),[],i⟩

theorem pack_eq {i j : ℕ} {u v : Word} : pack i u = pack j v ↔ i = j ∧ u = v := by
  constructor
  · intro e
    have a : i = j := by simpa only [leading_pack] using congrArg leading e
    subst j
    exact ⟨rfl,by simpa only [pack,List.append_cancel_left_eq,List.cons.injEq,true_and] using e⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def observed (i : ℕ) (p : NodeRecord) :=
  mark i p.hashLength p.index.length p.seed.length p.transcript.length
    (decodeFrom p.transcript.length p.index.length 0 p.transcript).isSome

def expected (N : NodeSpec) := mark N.inputWidth N.hashWidth N.outputWidth N.seedWidth N.challenges true

theorem length_of_decode {n k pos : ℕ} {t : Transcript} {d : PublicTranscript n k}
    (h : decodeFrom n k pos t = some d) : t.length = n := by
  induction n generalizing t pos with
  | zero => cases t <;> first | rfl | contradiction
  | succ n ih =>
    rcases t with _|⟨⟨(_|⟨b,(_|⟨a,r⟩)⟩),w⟩,l⟩ <;> try contradiction
    rw [decodeFrom] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,e,_⟩ := Option.bind_eq_some_iff.mp h
    exact congrArg Nat.succ (ih e)

theorem match_iff (i : ℕ) (p : NodeRecord) (N : NodeSpec) :
    expected N = observed i p ↔ N.validRecord p = true ∧ i = N.inputWidth := by
  simp only [expected,observed,mark,NodeRecord.mk.injEq,pack_eq,List.cons.injEq,true_and,and_true,
    NodeSpec.validRecord,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨h,o,s,c,k⟩,a⟩
    exact ⟨⟨⟨⟨h.symm,o.symm⟩,s.symm⟩,by rw [c,o]; exact k.symm⟩,a.symm⟩
  · rintro ⟨⟨⟨⟨h,o⟩,s⟩,k⟩,a⟩
    have c : p.transcript.length = N.challenges := by
      obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp k
      exact length_of_decode hd
    exact ⟨⟨h.symm,o.symm,s.symm,c.symm,by rw [c,o]; exact k.symm⟩,a.symm⟩

def template (second : Bool) : Shape → FirstTree
  | .source _ p q => .leaf (expected (if second then q else p)) []
  | .parent _ p q n v => .parent (expected (if second then q else p)) n fun i => template second (v i)

def first : FirstTree → FirstTree
  | .leaf p y => .leaf (observed y.length p) []
  | .parent p n v => .parent (observed ((List.ofFn fun i => (v i).index).flatten.length) p)
      n fun i => first (v i)

def second : Tree → FirstTree
  | .leaf _ q _ x => .leaf (observed x.length q) []
  | .parent _ q n v => .parent (observed (childInput Tree.secondIndex v).length q)
      n fun i => second (v i)

theorem first_iff (F : Shape) (f : FirstTree) :
    F.validFirst f = true ↔ template false F = first f := by
  induction F generalizing f with
  | source =>
    cases f <;> simp [Shape.validFirst,template,first,match_iff]
  | parent _ p q a v ih =>
    cases f with
    | leaf => simp [Shape.validFirst,template,first]
    | parent r n w =>
      by_cases e : a = n
      · subst n
        simp [Shape.validFirst,template,first,match_iff,funext_iff,ih]
      · simp [Shape.validFirst,template,first,e]

theorem second_iff (F : Shape) (t : Tree) :
    F.validSecond t = true ↔ template true F = second t := by
  induction F generalizing t with
  | source =>
    cases t <;> simp [Shape.validSecond,template,second,match_iff]
  | parent _ p q a v ih =>
    cases t with
    | leaf => simp [Shape.validSecond,template,second]
    | parent p r n w =>
      by_cases e : a = n
      · subst n
        simp [Shape.validSecond,template,second,match_iff,funext_iff,ih]
      · simp [Shape.validSecond,template,second,e]

end OwfCommit.V19HonestProofStamp
