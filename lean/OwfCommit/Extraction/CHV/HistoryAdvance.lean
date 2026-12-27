import OwfCommit.Extraction.CHV.HistoryRouter
import OwfCommit.Extraction.CHV.RetainedTag

/-! The retained fine tag occupies exactly the completed row's slot.
Advancing one row extends the legal routing invariant and preserves
the untouched blank slots. A final row has no successor node. -/
namespace OwfCommit.CHVHistoryAdvance

open Matrix InteractiveHashing CHVGlobalPadding CHVHistoryRouter HeavyParentInstrument
open scoped Classical
noncomputable section

attribute [local instance] CHVGlobalPadding.nodeFintype
open private OwfCommit.CHVHistoryRouter.rootDepth OwfCommit.CHVHistoryRouter.rootRecords
  from OwfCommit.Extraction.CHV.HistoryRouter

variable {Q : Type} {d : ℕ} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "Bank₀" => CHVGlobalPadding.Bank (Slot P r k p q)
local notation "Context₀" => Context P (r := r) (k := k) (p := p) (q := q)
local notation "TopWalk" => Walk P r k p q

/-- A live native fine report, including the Kraus rank stored on the
bank. It can be a final report with no next node. -/
inductive Step : (m pos : ℕ) → Q → Type
  | row (m pos : ℕ) (ctrl : Q) (h : Bits (k+m)) (a : (P pos (k+m) ctrl h).Path)
      (i : Fin ((P pos (k+m) ctrl h).instrument.rank a))
      (b : Bool) (ctrl' : Q) (ok : (P pos (k+m) ctrl h).report a = some (b,ctrl')) :
      Step (m+1) pos ctrl

/-- The local one-row walk exists exactly when a next node remains. -/
def Step.successor {m pos : ℕ} {ctrl : Q} : Step P (k := k) m pos ctrl → Option (Walk P m k pos ctrl)
  | .row 0 _ _ _ _ _ _ _ _ => none
  | .row (m+1) pos ctrl h a _ b ctrl' ok =>
    some (.next (m+1) k pos ctrl h a b ctrl' ok (.here m k (pos+1) ctrl'))

theorem Step.successor_exists {m pos : ℕ} {ctrl : Q} (step : Step P (k := k) m pos ctrl) :
    (∃ s, step.successor P = some s) ↔ 1 < m := by
  cases step with
  | row m _ _ _ _ _ _ _ _ =>
    cases m <;> simp [Step.successor]

theorem Step.terminal_iff {m pos : ℕ} {ctrl : Q} (step : Step P (k := k) m pos ctrl) :
    step.successor P = none ↔ m = 1 := by
  cases step with
  | row m _ _ _ _ _ _ _ _ =>
    cases m <;> simp [Step.successor]

/-- The rooted routing context at the end of a legal walk. -/
def after : {m pos : ℕ} → {ctrl : Q} → Context₀ m pos ctrl → (t : Walk P m k pos ctrl) →
    Context₀ (remaining P t) (position P t) (reached P t)
  | _, _, _, C, .here .. => C
  | _, _, _, C, .next _ _ _ _ h a _ _ ok t => after (C.next P h a ok) t

theorem encoded_graft (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (t : Walk P m k pos ctrl) (C : Context₀ m pos ctrl)
    (u : Walk P (remaining P t) k (position P t) (reached P t)) :
    Encoded P bank C (graft P t u) ↔ Encoded P bank C t ∧ Encoded P bank (after P C t) u := by
  induction t with
  | here => simp only [Encoded,graft,after,true_and]; rfl
  | next _ _ _ _ h a _ _ ok t ih =>
    simp only [graft,Encoded,after,and_assoc]
    exact and_congr Iff.rfl (ih bank (C.next P h a ok) u)

def Step.inputNode {m pos : ℕ} {ctrl : Q} (C : Context₀ m pos ctrl) :
    Step P (k := k) m pos ctrl → Node P r k p q
  | .row .. => C.node (.inl ())

theorem Step.inputNode_after {m pos : ℕ} {ctrl : Q} (t : Walk P m k pos ctrl) (C : Context₀ m pos ctrl)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t)) :
    step.inputNode P (after P C t) = C.node (visited P t) := by
  induction t with
  | here => cases step; rfl
  | next _ _ _ _ h a _ _ ok t ih =>
    exact ih (C.next P h a ok) step

/-- The physical workspace tag read out by the fine native row. -/
def Step.tag : {m pos : ℕ} → {ctrl : Q} → (C : Context₀ m pos ctrl) →
    (step : Step P (k := k) m pos ctrl) → CHVFullSpaceNode.Workspace (nodeRows P (step.inputNode P C))
  | _, _, _, C, .row _ _ _ h a i _ _ _ =>
    some ((OwfCommit.CHVHistoryRouter.rootRecords P C).symm ⟨h,a,i⟩)

/-- Store this row's tag and leave every other slot as it was. -/
def Step.write {m pos : ℕ} {ctrl : Q} (C : Context₀ m pos ctrl)
    (step : Step P (k := k) m pos ctrl) (bank : Bank₀) : Bank₀ :=
  Function.update bank (depth P (step.inputNode P C))
    (slotEmbedding P r k p q (step.inputNode P C) (step.tag P C))

@[simp] theorem Step.write_here {m pos : ℕ} {ctrl : Q} (C : Context₀ m pos ctrl)
    (step : Step P (k := k) m pos ctrl) (bank : Bank₀) :
    step.write P C bank (depth P (step.inputNode P C)) =
      slotEmbedding P r k p q (step.inputNode P C) (step.tag P C) := by
  simp [Step.write]

theorem Step.write_other {m pos : ℕ} {ctrl : Q} (C : Context₀ m pos ctrl)
    (step : Step P (k := k) m pos ctrl) (bank : Bank₀) (i : Fin r)
    (different : i ≠ depth P (step.inputNode P C)) :
    step.write P C bank i = bank i := by
  simp [Step.write,Function.update_of_ne,different]

private theorem encoded_current (bank : Bank₀) {m pos : ℕ} {ctrl : Q}
    (C : Context₀ m pos ctrl) (step : Step P (k := k) m pos ctrl)
    (u : Walk P m k pos ctrl) (next : step.successor P = some u) :
    Encoded P (step.write P C bank) C u ∧ length P u = 1 := by
  cases step with
  | row m pos ctrl h a i b ctrl' report =>
    cases m with
    | zero => exact nomatch next
    | succ m =>
      change some (Walk.next (m+1) k pos ctrl h a b ctrl' report (.here m k (pos+1) ctrl')) = some u at next
      cases Option.some.inj next
      constructor
      · change (∃ j, _ = recordWord P C ⟨h,a,j⟩) ∧ True
        exact ⟨⟨i,Step.write_here P C (.row (m+1) pos ctrl h a i b ctrl' report) bank⟩,trivial⟩
      · rfl

/-- All slots at and beyond the next free depth are blank. -/
def BlankFrom (bank : Bank₀) (first : ℕ) : Prop :=
  ∀ i : Fin r, first ≤ i.val → bank i = 0

local notation "initial" => (Context.initial P (r := r) (k := k) (p := p) (q := q))

theorem write_depth (t : TopWalk) (step : Step P (k := k) (remaining P t) (position P t) (reached P t)) :
    (depth P (step.inputNode P (after P initial t))).val = length P t := by
  rw [Step.inputNode_after]
  exact visited_depth P t

theorem earlier_unchanged (bank : Bank₀) (t : TopWalk)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t))
    (i : Fin r) (earlier : i.val < length P t) :
    step.write P (after P initial t) bank i = bank i :=
  Step.write_other P _ _ _ _ (fun eq => (Nat.ne_of_lt earlier)
    ((congrArg Fin.val eq).trans (write_depth P t step)))

theorem current_blank (bank : Bank₀) (t : TopWalk)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t))
    (blank : BlankFrom P bank (length P t)) :
    bank (depth P (step.inputNode P (after P initial t))) = 0 :=
  blank _ (write_depth P t step).ge

theorem later_blank (bank : Bank₀) (t : TopWalk)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t))
    (blank : BlankFrom P bank (length P t)) :
    BlankFrom P (step.write P (after P initial t) bank) (length P t+1) := by
  intro i later
  have different : i ≠ depth P (step.inputNode P (after P initial t)) := by
    intro eq
    have eqVal := (congrArg Fin.val eq).trans (write_depth P t step)
    omega
  rw [Step.write_other P _ _ _ _ different]
  exact blank _ (by omega)

/-- The updated bank encodes the grafted legal successor and its next
workspace is still blank. The input uses the actual fine tag, even when
several fine paths have the same public response. -/
theorem advance (bank : Bank₀) (t : TopWalk)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t))
    (u : Walk P (remaining P t) k (position P t) (reached P t))
    (next : step.successor P = some u)
    (encoded : Encoded P bank initial t) (blank : BlankFrom P bank (length P t)) :
    let post := step.write P (after P initial t) bank
    Encoded P post initial (graft P t u) ∧ length P (graft P t u) = length P t+1 ∧
      BlankFrom P post (length P (graft P t u)) ∧
      post (depth P (visited P (graft P t u))) = 0 := by
  let post := step.write P (after P initial t) bank
  have same := routeWalk_past P initial (transcript P t) post bank le_rfl
    (fun i before => earlier_unchanged P bank t step i (by
      simpa only [Nat.sub_self,Nat.zero_add,transcript_length] using before))
  have old : Encoded P post initial t :=
    (routeWalk_sound P post initial _ t (same.trans (routeWalk_encoded P bank t initial encoded))).2
  obtain ⟨fresh,one⟩ := encoded_current P bank _ step u next
  have len : length P (graft P t u) = length P t+1 := (graft_length P t u).trans (congrArg (_+·) one)
  have zeros : BlankFrom P post (length P (graft P t u)) := len ▸ later_blank P bank t step blank
  exact ⟨(encoded_graft P post t initial u).mpr ⟨old,fresh⟩,len,zeros,
    zeros _ (visited_depth P (graft P t u)).ge⟩

theorem terminal_depth (t : TopWalk)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t))
    (last : step.successor P = none) : length P t + 1 = r := by
  have remaining := (Step.terminal_iff P step).mp last
  have count := remaining_len P t
  omega

/-- The successor can immediately use the occupied post-state as its
initialized input. Its public-only gate performs the native row on
that state with all completed tags still in the bank. -/
theorem occupied_publicGate_after (bank : Bank₀) (t : TopWalk)
    (step : Step P (k := k) (remaining P t) (position P t) (reached P t))
    (u : Walk P (remaining P t) k (position P t) (reached P t))
    (next : step.successor P = some u)
    (encoded : Encoded P bank initial t) (blank : BlankFrom P bank (length P t))
    (h : Bits (location P r k p q (visited P (graft P t u))).width) :
    let C := after P initial t
    let current := step.inputNode P C
    let n := visited P (graft P t u)
    let post := step.write P C bank
    publicGate P (transcript P (graft P t u)) (encodeRow (location P r k p q n).pos h) *
        CHVRetainedTag.occupied P current (fun i => bank i.1) (step.tag P C) =
      nativeInjection P r k p q n (fun i => post i.1) *
        (CHVFullSpaceNode.gate (nodeRows P n) h * CHVFullSpaceNode.initRegister (nodeRows P n)) := by
  let C := after P initial t
  let current := step.inputNode P C
  let n := visited P (graft P t u)
  let post := step.write P C bank
  let op := publicGate P (r := r) (k := k) (p := p) (q := q)
    (transcript P (graft P t u)) (encodeRow (location P r k p q n).pos h)
  have invariant := advance P bank t step u next encoded blank
  have kept : (fun i : {i : Fin r // i ≠ depth P current} => bank i.1) =
      (fun i : {i : Fin r // i ≠ depth P current} => post i.1) :=
    funext fun i => (Step.write_other P C step bank i.1 i.2).symm
  have entered := CHVRetainedTag.next_input P current post (step.tag P C) (Step.write_here P C step bank)
    n invariant.2.2.2
  have routed := publicGate_native_injection P post (graft P t u) invariant.1 h
  change op * CHVRetainedTag.occupied P current _ (step.tag P C) =
    nativeInjection P r k p q n _ * _
  rw [kept,entered,← Matrix.mul_assoc]
  have agrees : op * nativeInjection P r k p q n (fun i => post i.1) =
      nativeInjection P r k p q n (fun i => post i.1) * CHVFullSpaceNode.gate (nodeRows P n) h := routed
  rw [agrees,Matrix.mul_assoc]

end
end OwfCommit.CHVHistoryAdvance
