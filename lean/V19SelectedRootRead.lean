import V19FirstIdentification
import V19PlannedNative
import V19SelectedData

/-! Identify the canonical first-root reader with the selected native sender. -/
namespace OwfCommit.V19SelectedRootRead

open InteractiveHashing InterleavedHiding NativeHonestTree NativeSubtreeHiding ClassicalInteraction
open V19Parameters V19RootWireLaw V19RootReplay V19PlannedVisits V19PlannedNative
open V19NativeParentRead (childJobs childIndices)
open scoped Classical

noncomputable section

private theorem done_cast {X : Type} {bound a b : ℕ}
    (width : a = b) (U : Protocol X (Bits a) (WireWord bound)) (x : X) (w : Transcript) :
    doneValue (V19NodeProtocol.observe x (width ▸ U : Protocol X (Bits b) (WireWord bound))
      (V19NodeProtocol.flattenWire w)) =
      (doneValue (V19NodeProtocol.observe x U (V19NodeProtocol.flattenWire w))).map
        (fun v : Bits a => (width ▸ v : Bits b)) := by
  subst b
  cases doneValue (V19NodeProtocol.observe x U (V19NodeProtocol.flattenWire w)) <;> rfl

private theorem index_cast {a b : ℕ} (width : a = b) (t : Tree) (w : Transcript) :
    (V19PlannedNative.nativeIndex a t w).map (fun v : Bits a => (width ▸ v : Bits b)) =
      V19PlannedNative.nativeIndex b t w := by
  subst b
  cases V19PlannedNative.nativeIndex a t w <;> rfl

private theorem native_root_spec (t : TwoPhaseTape) (im : Message → Message) :
    (t.firstTree im).rootJob.spec =
      (match NativeTape.Reader.shapeOf t with | .source _ p _ => p | .parent _ p _ _ _ => p) := by
  cases t <;> rfl

private theorem regular_root_spec (w : ℕ → NodeSpec × NodeSpec) (l id : ℕ) :
    (match Shape.regular w l id with | .source _ p _ => p | .parent _ p _ _ _ => p) = (w l).1 := by
  cases l <;> rfl

private theorem tagged_childJobs {arity : ℕ} (ch : Fin arity → Tree) :
    (taggedJobs ch).map Prod.snd = childJobs ch := by
  simp [taggedJobs, childJobs, List.map_flatten, List.map_ofFn, Function.comp_def]

theorem rootRead_length (S : NodeSpec) (input : Bits S.inputWidth) (seed : Bits S.seedWidth)
    (w : Transcript) (i : Bits S.outputWidth) (found : rootRead S input seed w = some i) : w.length = S.rounds := by
  unfold rootRead at found
  cases progress : S.localRun input seed w with
  | send msg => simp [progress] at found
  | abort => simp [progress] at found
  | complete t =>
    have same := (complete_exchange 0 (S.label input seed) w t progress).1
    exact (congrArg List.length same).trans (exchanges_length 0 t)

section Root

variable {n d N : ℕ} {f : Bits n → Bits d} (A : TreeThresholds f (depth n))
  (normal : output n 0 < n) (hN : 0 < N) (bound : ℕ) (room : 1 ≤ bound)

private abbrev S := phaseSpec hN A false
private abbrev W := widths d (selected A N) normal
private abbrev P := rootSchedule A N normal bound room

private theorem child_observe (fits : ∀ l ≤ depth n, 7*(V19RecursiveTape.firstSpec A N normal l).inputWidth ≤ bound)
    (i : Fin N) (key : ℕ) (t : TwoPhaseTape) (typed : NativeTape.Reader.shapeOf t = Shape.regular (W (N := N) A normal) (depth n) key)
    (padded : PaddedSources n d t) (w : Transcript) (full : w.length = rounds (t.firstTree (image f)).firstOrder) :
    doneValue (V19NodeProtocol.observe (V19RecursiveTape.read A N normal (depth n) t)
      (((P A normal bound room).children i).child A N normal) (V19NodeProtocol.flattenWire w)) =
      V19PlannedNative.nativeIndex (k n) (t.firstTree (image f)) w := by
  let U := (levelPlan A N normal bound (depth n) le_rfl).protocol
  let x := V19RecursiveTape.read A N normal (depth n) t
  change doneValue (V19NodeProtocol.observe x (final_output n ▸ U : Protocol _ (Bits (k n)) (WireWord bound))
    (V19NodeProtocol.flattenWire w)) = _
  rw [done_cast (final_output n) U x w]
  have law := level_observe A N normal bound fits (depth n) key le_rfl t typed padded w full
  exact (congrArg (Option.map (fun v : Bits (output n (depth n)) => (final_output n ▸ v : Bits (k n)))) law).trans
    (index_cast (final_output n) _ _)

/-- For a regular selected child forest, the canonical first reader and the
actual sources-first native root return the same optional private index. -/
theorem firstRead_eq_native (fits : ∀ l ≤ depth n, 7*(V19RecursiveTape.firstSpec A N normal l).inputWidth ≤ bound)
    (id : ℕ) (seed : Bits (S A hN).seedWidth) (child : Fin N → TwoPhaseTape) (offset : Fin N → ℕ)
    (shapes : ∀ i, NativeTape.Reader.shapeOf (child i) = Shape.regular (W (N := N) A normal) (depth n) (offset i))
    (padded : ∀ i, PaddedSources n d (child i))
    (unique : ((Tree.join id (S A hN) seed N (fun i => (child i).firstTree (image f))).firstOrder.map Job.id).Nodup)
    (w : Transcript) :
    firstRead hN (P A normal bound room) (fun i => V19RecursiveTape.read A N normal (depth n) (child i)) seed w =
      V19PlannedNative.nativeIndex N (Tree.join id (S A hN) seed N (fun i => (child i).firstTree (image f))) w := by
  let ch := fun i => (child i).firstTree (image f)
  let R := S A hN
  let T := Tree.join id R seed N ch
  let p := childrenWire R w
  let u := rootWire R w
  let todo := order A N normal N (depth n)
  let x := fun i => V19RecursiveTape.read A N normal (depth n) (child i)
  let visits := (P (N := N) A normal bound room).visits
  have nativeOrder := V19NativeParentRead.firstOrder_join id R seed ch
  change (T.firstOrder.map Job.id).Nodup at unique
  rw [nativeOrder, List.map_append] at unique
  have noRepeat : ((childJobs ch).map Job.id).Nodup := unique.of_append_left
  have fresh : id ∉ (childJobs ch).map Job.id := by
    intro mem
    exact (List.nodup_append.mp unique).2.2 id mem id (by simp [Job.parent]) rfl
  obtain ⟨owner,visits_eq,origin,closed⟩ := tagged_projection ⟨0,hN⟩ child (image f)
    (by simpa only [tagged_childJobs] using noRepeat)
  simp only [tagged_childJobs] at visits_eq origin closed
  have exactVisits : V19SubtreeWire.visits owner (childJobs ch) = todo :=
    visits_eq.trans (taggedVisits_order A N normal child (image f) offset le_rfl shapes)
  have visits_length : rounds (childJobs ch) = todo.length := by
    rw [← exactVisits, V19SubtreeWire.visits_length]
  have full_length : rounds T.firstOrder = rounds (childJobs ch) + R.rounds := by
    change rounds (Tree.join id R seed N ch).firstOrder = _
    rw [nativeOrder]
    simp [rounds, Job.parent]
  have followed : follows visits todo := rootSchedule_order A N normal bound room
  change firstRead hN (P A normal bound room) x seed w = V19PlannedNative.nativeIndex N T w
  by_cases full : w.length = rounds T.firstOrder
  · have preLen : p.length = rounds (childJobs ch) := by
      unfold p childrenWire
      rw [List.length_take, full, full_length, Nat.add_sub_cancel]
      exact min_eq_left (Nat.le_add_right _ _)
    have len : p.length = todo.length := preLen.trans visits_length
    have localLaw (i : Fin N) : doneValue (V19NodeProtocol.observe (x i)
        ((P A normal bound room).children i |>.child A N normal)
        (V19NodeProtocol.flattenWire (V19SubtreeWire.history i todo p))) =
          V19PlannedNative.nativeIndex (k n) (ch i) (V19SubtreeWire.history i todo p) := by
      have elapsed := history_length i todo p len
      rw [order_count A N normal N (depth n) i] at elapsed
      rw [← first_rounds A N normal (depth n) _ le_rfl (child i) (shapes i)] at elapsed
      exact child_observe A normal bound room fits i (offset i) (child i) (shapes i) (padded i) _ elapsed
    have childRead := read_children visits todo followed ch owner x p len exactVisits closed origin localLaw
    have widths_eq (i : Fin N) : (ch i).rootJob.spec.outputWidth = k n := by
      change ((child i).firstTree (image f)).rootJob.spec.outputWidth = _
      rw [native_root_spec, shapes i, regular_root_spec]
      exact (congrArg Prod.fst (width_output (d := d) (selected A N) normal (depth n))).trans (final_output n)
    have root := V19NativeParentRead.joinIndex id R seed ch (k n) rfl noRepeat fresh widths_eq w
    change (V19ScheduleRead.read visits x p).bind (fun z => rootRead R (NativeTargetHash.pack z) seed u) = _
    rw [childRead, Option.bind_assoc]
    exact root.symm
  · rw [nativeIndex_eq_none_of_length_ne N T w full]
    cases result : firstRead hN (P A normal bound room) x seed w with
    | none => rfl
    | some i =>
      change ((V19ScheduleRead.read visits x p).bind (fun z => rootRead R (NativeTargetHash.pack z) seed u)) = some i at result
      obtain ⟨values,childRead,read⟩ := Option.bind_eq_some_iff.mp result
      have pLen := V19PlannedRead.length_of_some visits todo followed x p values childRead
      have uLen := rootRead_length R (NativeTargetHash.pack values) seed u i read
      have whole : p ++ u = w := List.take_append_drop _ _
      have eq : w.length = rounds T.firstOrder := by
        rw [← whole, List.length_append, pLen, uLen, ← visits_length, full_length]
      exact (full eq).elim

end Root

section Selected

open V19RecursiveTape

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F)
  (f : FunctionFamily D) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev count := rootCount K f (n := n)
private abbrev positiveCount : 0 < count K f (n := n) := Nat.zero_lt_succ _

/-- On the selected real sender tape, the planned reader returns the native
index on every physical wire, with the same rejection of incomplete wires. -/
theorem actual_eq_planned (s : SenderTape K f (n := n)) (w : Transcript) :
    V19FirstIdentification.actual K f normal A s w = V19FirstIdentification.planned K f normal A s w := by
  let N := count K f (n := n)
  let R := phaseSpec (positiveCount K f (n := n)) A false
  let g := rootSeed K f normal A s
  let tape := V19MembershipTape.nativeTape K f normal A s
  obtain ⟨q,ch,tree,cert⟩ := V19SelectedData.root_data K f normal A s
  have shape := nativeTape_shape K f normal A s
  have unique : ((tape.firstTree (image (f n))).firstOrder.map Job.id).Nodup :=
    firstOrder_ids (image (f n)) (by rw [shape]; exact Shape.v19_ids_nodup _ _ _ _)
  have firstTree : tape.firstTree (image (f n)) = Tree.join 0 R g N (fun i => (ch i).firstTree (image (f n))) := by
    change V19MembershipTape.nativeTape K f normal A s = _ at tree
    unfold tape
    rw [tree]
    rfl
  rw [firstTree] at unique
  have reads : readChildren K f normal A s = fun i => V19RecursiveTape.read A N normal (depth n) (ch i) := by
    unfold readChildren
    rw [tree]
    funext i
    simp [V19MembershipTape.children, N]
  have boundRoom : 1 ≤ V19FirstIdentification.bound K f (n := n) := by
    unfold V19FirstIdentification.bound
    omega
  have exactRead := firstRead_eq_native A normal (positiveCount K f (n := n))
    (V19FirstIdentification.bound K f (n := n)) boundRoom
    (fun l _ => V19SelectedData.level_fits K f normal A l) 0 g ch (fun i => 1+i.val*subtreeSize (depth n))
    (fun i => (cert i).1) (fun i => (cert i).2) unique w
  have all : V19FirstIdentification.planned K f normal A s w = V19FirstRows.nativeOutput K f tape w := by
    unfold V19FirstIdentification.planned
    rw [reads]
    unfold V19FirstRows.nativeOutput
    rw [firstTree]
    exact exactRead
  unfold V19FirstIdentification.actual
  have clock := V19SelectedData.first_rounds K f normal A s
  by_cases full : w.length = (V19Grid.schedule K f).firstRounds n
  · rw [ite_eq_left full]
    exact all.symm
  · rw [ite_eq_right full, all]
    exact (nativeIndex_eq_none_of_length_ne N (tape.firstTree (image (f n))) w (fun h => full (h.trans clock.symm))).symm

/-- The compiled first-phase rows for the canonical selected v19 variant
follow from the actual schedule and sender tape. -/
theorem completed {messages : Finset Message} (Q : ReplyPolicy messages) :
    V19FirstRows.Completed K f normal A Q ((V19FirstIdentification.schedule K f normal A).localRun Q) :=
  V19FirstIdentification.completed K f normal A (actual_eq_planned K f normal A) Q

end Selected

end
end OwfCommit.V19SelectedRootRead
