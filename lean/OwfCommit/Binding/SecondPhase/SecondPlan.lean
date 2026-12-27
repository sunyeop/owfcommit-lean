import OwfCommit.Protocol.Traffic.ParsedOpening
import OwfCommit.Recording.Coverage.PlannedVisits

/-! Canonical second-phase plans on the native postorder schedule. -/
namespace OwfCommit.SecondPlan

open ClassicalInteraction InterleavedHiding NativeHonestTree NativeSubtreeHiding
open ThresholdParameters OpenedRecursion PlannedVisits
open RecursiveHiding (thresholdAt thresholdAt_selected)
open scoped Classical

noncomputable section

variable {n d : ℕ} {f : Bits n → Bits d}
variable (A : TreeThresholds f (depth n)) (roots : ℕ) (normal : output n 0 < n)

set_option allowUnsafeReducibility true in
attribute [local reducible] OpenedRecursion.Tape

/-- Enough room for each native row, including the final root's row. -/
def alphabet (n roots d : ℕ) : ℕ := 7 * ExchangeCost.nodeWidthBound n roots d

theorem alphabet_room (normal : output n 0 < n) (roots d : ℕ) : 1 ≤ alphabet n roots d := by
  have pos := output_pos n 0
  unfold alphabet ExchangeCost.nodeWidthBound
  omega

def secondSpec : ℕ → NodeSpec
  | 0 => SourceHiding.source A roots normal true
  | l+1 => internal n l (thresholdAt A l) true

theorem secondSpec_selected (l : ℕ) (inRange : l ≤ depth n) :
    (widths d (selected A roots) normal l).2 = secondSpec A roots normal l := by
  cases l with
  | zero => rfl
  | succ l =>
    have below : l < depth n := inRange
    simp only [widths, secondSpec, below, dite_true, thresholdAt_selected A roots below]

theorem alphabet_fits (l : ℕ) : 7 * (secondSpec A roots normal l).inputWidth ≤ alphabet n roots d := by
  apply Nat.mul_le_mul_left
  cases l with
  | zero =>
    change max n d ≤ ExchangeCost.nodeWidthBound n roots d
    rw [max_le_iff]
    unfold ExchangeCost.nodeWidthBound
    omega
  | succ l =>
    change 7*output n l ≤ ExchangeCost.nodeWidthBound n roots d
    have lower : depth n - l ≤ depth n := Nat.sub_le _ _
    unfold output at normal ⊢
    unfold ExchangeCost.nodeWidthBound
    omega

include normal in
theorem alphabet_fits_root (positive : 0 < roots) :
    7 * (rootSpec n roots (selected A roots).2.2 positive true).inputWidth ≤ alphabet n roots d := by
  apply Nat.mul_le_mul_left
  change roots*k n ≤ ExchangeCost.nodeWidthBound n roots d
  have width : k n ≤ n := by unfold output at normal; omega
  exact (Nat.mul_le_mul_left roots width).trans (by unfold ExchangeCost.nodeWidthBound; omega)

/-- Each child's whole postorder run precedes the next child's run. -/
def roundsAt : ℕ → ℕ
  | 0 => (secondSpec A roots normal 0).rounds
  | l+1 => 7 * roundsAt l + (secondSpec A roots normal (l+1)).rounds

def order (arity l : ℕ) : List (Fin arity) := PlannedVisits.pass arity (roundsAt A roots normal l)

theorem order_count (arity l : ℕ) (i : Fin arity) : (order A roots normal arity l).count i = roundsAt A roots normal l :=
  PlannedVisits.pass_count _ _ _

theorem order_length (arity l : ℕ) : (order A roots normal arity l).length = arity * roundsAt A roots normal l :=
  PlannedVisits.pass_length _ _

structure LevelPlan (bound l : ℕ) where
  protocol : Protocol (Tape A roots normal l) (Bits (output n l)) (WireWord bound)
  plan : Plan A roots normal l protocol
  timed : Timed (roundsAt A roots normal l) protocol

private def assembleChildren (bound l : ℕ) (child : LevelPlan A roots normal bound l) :
    {P : Scheduled (fun _ : Fin 7 => child.protocol) // follows P (order A roots normal 7 l)} :=
  assemble (order A roots normal 7 l) (fun _ => child.protocol) (fun i => by
    rw [order_count]
    exact child.timed)

/-- Build the selected second-phase protocol at any level without using
the contents of its first opening. -/
def levelPlan (bound : ℕ) : (l : ℕ) → l ≤ depth n → LevelPlan A roots normal bound l
  | 0, _ =>
    { protocol := SourceProtocol.protocol A roots normal true bound
      plan := .leaf
      timed := native_timed (secondSpec A roots normal 0) _ }
  | l+1, valid =>
    let child := levelPlan bound l (Nat.le_of_lt valid)
    let schedule := assembleChildren A roots normal bound l child
    let N := secondSpec A roots normal (l+1)
    { protocol := SubtreeStep.compose N NativeTargetHash.pack schedule.1
      plan := .parent valid (fun _ => child.plan) schedule.1
      timed := by
        have h := compose_timed N NativeTargetHash.pack schedule.1 (order A roots normal 7 l) schedule.2
        rwa [order_length] at h }

def childAssembly (bound level : ℕ) (valid : level ≤ depth n) :
    {P : Scheduled (fun _ : Fin 7 => (levelPlan A roots normal bound level valid).protocol) //
      follows P (order A roots normal 7 level)} :=
  assembleChildren A roots normal bound level (levelPlan A roots normal bound level valid)

theorem levelPlan_succ_protocol (bound level : ℕ) (valid : level+1 ≤ depth n) :
    (levelPlan A roots normal bound (level+1) valid).protocol =
      SubtreeStep.compose (secondSpec A roots normal (level+1)) NativeTargetHash.pack
        (childAssembly A roots normal bound level (Nat.le_of_lt valid)).1 := rfl

private theorem timed_cast {X M : Type} {a b r : ℕ} (e : a = b) (P : Protocol X (Bits a) M) (h : Timed r P) :
    Timed r (e ▸ P : Protocol X (Bits b) M) := by subst b; exact h

private def finalPlan (o : Opening A roots normal (depth n)) : FinalPlan A roots normal (alphabet n roots d) :=
  let child := levelPlan A roots normal (alphabet n roots d) (depth n) le_rfl
  ⟨o,child.protocol,child.plan⟩

private def rootAssembly (openings : Fin roots → Opening A roots normal (depth n)) :
    {P : Scheduled (fun i => (finalPlan A roots normal (openings i)).child A roots normal) //
      follows P (order A roots normal roots (depth n))} :=
  assemble (order A roots normal roots (depth n)) (fun i => (finalPlan A roots normal (openings i)).child A roots normal)
    (fun i => by
      rw [order_count]
      let child := levelPlan A roots normal (alphabet n roots d) (depth n) le_rfl
      exact timed_cast (final_output n) child.protocol child.timed)

omit roots in
/-- Attach each parsed opening to its canonical continuation, then run
those continuations in the native root-child order. -/
def rootSchedule (input : ℕ) (openings : Fin (input+1) → Opening A (input+1) normal (depth n)) :
    RootSchedule A normal input where
  bound := alphabet n (input+1) d
  room := alphabet_room normal _ _
  children := fun i => finalPlan A (input+1) normal (openings i)
  visits := (rootAssembly A (input+1) normal openings).1

omit roots in
theorem rootSchedule_opening (input : ℕ) (openings : Fin (input+1) → Opening A (input+1) normal (depth n))
    (i : Fin (input+1)) : ((rootSchedule A normal input openings).children i).opening = openings i := rfl

omit roots in
theorem rootSchedule_order (input : ℕ) (openings : Fin (input+1) → Opening A (input+1) normal (depth n)) :
    follows (rootSchedule A normal input openings).visits (order A (input+1) normal (input+1) (depth n)) :=
  (rootAssembly A (input+1) normal openings).2

omit roots in
theorem rootSchedule_child (input : ℕ) (openings : Fin (input+1) → Opening A (input+1) normal (depth n))
    (i : Fin (input+1)) : ((rootSchedule A normal input openings).children i).child A (input+1) normal =
      ((final_output n) ▸ (levelPlan A (input+1) normal (alphabet n (input+1) d) (depth n) le_rfl).protocol :
        Protocol (Tape A (input+1) normal (depth n)) (Bits (k n)) (WireWord (alphabet n (input+1) d))) := rfl

private theorem clock_flat {arity : ℕ} (jobs : Fin arity → NativeTape.Reader.Jobs) :
    NativeTreeProtocol.clock (List.ofFn jobs).flatten = ∑ i, NativeTreeProtocol.clock (jobs i) := by
  simp [NativeTreeProtocol.clock, List.map_flatten, List.map_ofFn, List.sum_flatten, List.sum_ofFn]

theorem regular_clock (l id : ℕ) (valid : l ≤ depth n) :
    let shape := Shape.regular (widths d (selected A roots) normal) l id
    NativeTreeProtocol.clock (NativeTape.Reader.secondOrder shape) = roundsAt A roots normal l := by
  induction l generalizing id with
  | zero =>
    simp [Shape.regular, NativeTape.Reader.secondOrder, NativeTreeProtocol.clock, roundsAt]
    rfl
  | succ l ih =>
    let w := widths d (selected A roots) normal
    let ch := fun i : Fin 7 => Shape.regular w l (id+1+i.val*subtreeSize l)
    have child (i : Fin 7) : NativeTreeProtocol.clock (NativeTape.Reader.secondOrder (ch i)) =
        roundsAt A roots normal l := ih _ (Nat.le_of_lt valid)
    have last : NativeTreeProtocol.clock [(id,(w (l+1)).2)] = (secondSpec A roots normal (l+1)).rounds := by
      simpa [NativeTreeProtocol.clock,w] using congrArg NodeSpec.rounds (secondSpec_selected A roots normal (l+1) valid)
    change NativeTreeProtocol.clock ((List.ofFn fun i => NativeTape.Reader.secondOrder (ch i)).flatten ++
      [(id,(w (l+1)).2)]) = _
    have add (p q : NativeTape.Reader.Jobs) : NativeTreeProtocol.clock (p++q) =
        NativeTreeProtocol.clock p + NativeTreeProtocol.clock q := by simp [NativeTreeProtocol.clock]
    rw [add, clock_flat]
    simp only [child, last, roundsAt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

theorem native_rounds (l id : ℕ) (valid : l ≤ depth n) (t : TwoPhaseTape)
    (typed : NativeTape.Reader.shapeOf t = Shape.regular (widths d (selected A roots) normal) l id) :
    rounds t.secondTree.postorder = roundsAt A roots normal l := by
  rw [NativeTreeProtocol.clock_jobs, NativeTape.Reader.secondMetadata, typed]
  exact regular_clock A roots normal l id valid

/-- The native job prefix tagged by the child that owns each complete block. -/
def taggedPostorder {arity : ℕ} (children : Fin arity → Tree) : List (Fin arity × Job) :=
  (List.ofFn fun i => (children i).postorder.map (i,·)).flatten

theorem postorder_tagged {arity : ℕ} (parent : Job) (children : Fin arity → Tree) :
    (Tree.parent parent arity children).postorder = (taggedPostorder children).map Prod.snd ++ [parent] := by
  simp [taggedPostorder, Tree.postorder, List.map_flatten, List.map_ofFn, Function.comp_def]

def taggedVisits {arity : ℕ} (children : Fin arity → Tree) : List (Fin arity) :=
  visitSchedule ((taggedPostorder children).map fun t => (t.1,t.2.spec))

/-- The visits attached to the actual ordered child jobs are the planned
consecutive child blocks, with one tag per native exchange. -/
theorem native_tagged_order {arity l : ℕ} (children : Fin arity → TwoPhaseTape) (start : Fin arity → ℕ)
    (valid : l ≤ depth n) (typed : ∀ i, NativeTape.Reader.shapeOf (children i) =
      Shape.regular (widths d (selected A roots) normal) l (start i)) :
    taggedVisits (fun i => (children i).secondTree) = order A roots normal arity l := by
  unfold taggedVisits taggedPostorder order
  simp only [List.map_flatten, List.map_ofFn, List.map_map, Function.comp_def]
  exact PlannedVisits.visit_flat (fun i => (children i).secondTree.postorder) _
    (fun i => native_rounds A roots normal l (start i) valid (children i) (typed i))

private def shapeChildren (arity : ℕ) : Shape → Option (Fin arity → Shape)
  | .source .. => none
  | .parent _ _ _ a kids => if h : arity = a then some (fun i => kids (Fin.cast h i)) else none

section Parsed

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (family : FunctionFamily D) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (family n) (depth n))
  {messages : Finset Message} (Q : ReplyPolicy messages) {prior : Transcript}

private abbrev input := (ProtocolGrid.schedule K family).inputPred n

/-- No continuation data are required beyond the parsed first openings. -/
def ofParsed (O : ParsedOpening.ParsedAt Q K family h A prior) : RootSchedule A h (input K family (n := n)) :=
  rootSchedule A h (input K family (n := n)) O.children

theorem ofParsed_opening (O : ParsedOpening.ParsedAt Q K family h A prior) (i : Fin (input K family (n := n)+1)) :
    ((ofParsed K family h A Q O).children i).opening = O.children i := rfl

def toOpenedAt (O : ParsedOpening.ParsedAt Q K family h A prior) : CompletedRows.OpenedAt K family h A Q prior :=
  ParsedOpening.ParsedAt.toOpenedAt Q K family h A O (ofParsed K family h A Q O) (fun _ => rfl)

/-- The canonical plan follows the actual public postorder of the native
children retained by this parsed opening. Only the final parent job follows
the planned root-child visits. -/
theorem ofParsed_native_order (O : ParsedOpening.ParsedAt Q K family h A prior) :
    let children := fun i => (O.childTapes i).secondTree
    let tape := MembershipTape.nativeTape K family h A O.raw.1
    (∃ parent, tape.secondTree.postorder = (taggedPostorder children).map Prod.snd ++ [parent]) ∧
      follows (ofParsed K family h A Q O).visits (taggedVisits children) := by
  dsimp only
  let count := input K family (n := n)+1
  obtain ⟨p,q,native⟩ := O.nativeRoot
  have typed := PlannedVisits.nativeTape_shape K family h A O.raw.1
  rw [native] at typed
  have exactShape : NativeTape.Reader.shapeOf (.parent 0 p q count O.childTapes) =
      Shape.thresholdTree count (depth n)
        (rootSpec n count (selected A count).2.2 (Nat.zero_lt_succ _) false,
          rootSpec n count (selected A count).2.2 (Nat.zero_lt_succ _) true)
        (widths (D n) (selected A count) h) := typed
  let left := fun i : Fin count => NativeTape.Reader.shapeOf (O.childTapes i)
  let right := fun i : Fin count => Shape.regular (widths (D n) (selected A count) h)
    (depth n) (1+i.val*subtreeSize (depth n))
  have decoded : some left = some right := by
    calc
      some left = shapeChildren count (NativeTape.Reader.shapeOf (.parent 0 p q count O.childTapes)) := by
        simp [left, NativeTape.Reader.shapeOf, shapeChildren]
      _ = _ := congrArg (shapeChildren count) exactShape
      _ = some right := by simp [right, Shape.thresholdTree, shapeChildren]
  have child (i : Fin count) : NativeTape.Reader.shapeOf (O.childTapes i) =
      Shape.regular (widths (D n) (selected A count) h) (depth n) (1+i.val*subtreeSize (depth n)) :=
    congrFun (Option.some.inj decoded) i
  constructor
  · rw [native]
    exact ⟨_,postorder_tagged _ _⟩
  · rw [native_tagged_order A count h O.childTapes (fun i => 1+i.val*subtreeSize (depth n)) le_rfl child]
    exact rootSchedule_order A h (input K family (n := n)) O.children

end Parsed
end
end OwfCommit.SecondPlan
