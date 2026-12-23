import V19CHVScheduleComparison
import V19CHVStoppedHistory

/-! Fine native schedule paths after discarding each row's work register.
The path retains the authenticated native tag used by the history bank. -/
namespace OwfCommit.V19CHVNativeSchedule

open ClassicalInteraction InteractiveHashing Matrix V19HeavyParentInstrument SourceRootReadout
open V19CHVIdealStrategy V19CHVFullSpaceNode V19CHVScheduleComparison
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.V19CHVFullSpaceNode.getLive OwfCommit.V19CHVFullSpaceNode.getSwitched
  from V19CHVFullSpaceNode
open private OwfCommit.V19CHVIdealStrategy.rewindReport OwfCommit.V19CHVIdealStrategy.nextAfterRecord
  OwfCommit.V19CHVIdealStrategy.prepend from V19CHVIdealStrategy

section Row

variable {w d ref : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

structure Live (y : Bits (w+1)) (h : Bits w) where
  path : (P h).Path
  rank : Fin ((P h).instrument.rank path)
  bit : Bool
  control : Q
  report : (P h).report path = some (bit,control)
  compatible : bit = want y h

private def checkReport (y : Bits (w+1)) (h : Bits w) (a : (P h).Path)
    (i : Fin ((P h).instrument.rank a)) : (o : Option (Bool × Q)) →
      (P h).report a = o → Option (Live P y h)
  | none, _ => none
  | some (b,q), ok => if parity : b = want y h then some ⟨a,i,b,q,ok,parity⟩ else none

private theorem checkReport_eq (y : Bits (w+1)) (h : Bits w) (a : (P h).Path)
    (i : Fin ((P h).instrument.rank a)) {o : Option (Bool × Q)} (ok : (P h).report a = o) :
    checkReport P y h a i ((P h).report a) rfl = checkReport P y h a i o ok := by
  subst o
  rfl

def live (y : Bits (w+1)) (h : Bits w) : Bool → Workspace P → Option (Live P y h)
  | false, some ⟨g,a,i⟩ => if same : g = h then
      (by subst g; exact checkReport P y h a i ((P h).report a) rfl) else none
  | _, _ => none

@[simp] theorem live_coin (y : Bits (w+1)) (h : Bits w) (s : Workspace P) :
    live P y h true s = none := by cases s <;> rfl

@[simp] theorem live_blank (y : Bits (w+1)) (h : Bits w) (coin : Bool) :
    live P y h coin none = none := by cases coin <;> rfl

@[simp] theorem live_foreign (y : Bits (w+1)) (h g : Bits w) (foreign : g ≠ h)
    (a : (P g).Path) (i : Fin ((P g).instrument.rank a)) :
    live P y h false (some ⟨g,a,i⟩) = none := by simp [live,foreign]

private theorem live_current (y : Bits (w+1)) (h : Bits w) (a : (P h).Path)
    (i : Fin ((P h).instrument.rank a)) {o : Option (Bool × Q)} (ok : (P h).report a = o) :
    live P y h false (some ⟨h,a,i⟩) = checkReport P y h a i o ok := by
  simp only [live]
  exact checkReport_eq P y h a i ok

theorem live_invalid (y : Bits (w+1)) (h : Bits w) (a : (P h).Path)
    (i : Fin ((P h).instrument.rank a)) (ok : (P h).report a = none) :
    live P y h false (some ⟨h,a,i⟩) = none := live_current P y h a i ok

theorem live_incompatible (y : Bits (w+1)) (h : Bits w) (a : (P h).Path)
    (i : Fin ((P h).instrument.rank a)) {b : Bool} {q : Q}
    (ok : (P h).report a = some (b,q)) (bad : b ≠ want y h) :
    live P y h false (some ⟨h,a,i⟩) = none := by
  simp [live_current P y h a i ok,checkReport,bad]

@[simp] theorem live_tag (y : Bits (w+1)) (h : Bits w) (a : Live P y h) :
    live P y h false (some ⟨h,a.path,a.rank⟩) = some a := by
  cases a with
  | mk path rank bit control report compatible =>
    rw [live_current P y h path rank report]
    simp only [checkReport,compatible,dite_eq_left]

theorem live_some_iff (y : Bits (w+1)) (h : Bits w) (coin : Bool) (s : Workspace P)
    (a : Live P y h) : live P y h coin s = some a ↔ coin = false ∧ s = some ⟨h,a.path,a.rank⟩ := by
  constructor
  · cases coin with
    | true => simp
    | false =>
      rcases s with _ | ⟨g,path,rank⟩
      · simp
      by_cases same : g = h
      · subst g
        cases report : (P h).report path with
        | none => simp [live_current P y h path rank report,checkReport]
        | some x =>
          obtain ⟨bit,control⟩ := x
          by_cases compatible : bit = want y h
          · simp only [live_current P y h path rank report,checkReport,compatible,dite_eq_left,Option.some.injEq,
              true_and]
            intro same
            cases same
            rfl
          · simp [live_current P y h path rank report,checkReport,compatible]
      · simp [live_foreign P y h g same]
  · rintro ⟨rfl,rfl⟩
    exact live_tag P y h a

theorem live_exists_iff (y : Bits (w+1)) (h : Bits w) (coin : Bool) (s : Workspace P) :
    (∃ a, live P y h coin s = some a) ↔ coin = false ∧
      ∃ (a : (P h).Path) (i : Fin ((P h).instrument.rank a)) (b : Bool) (q : Q),
        s = some ⟨h,a,i⟩ ∧ (P h).report a = some (b,q) ∧ b = want y h := by
  constructor
  · rintro ⟨a,found⟩
    obtain ⟨accepted,tag⟩ := (live_some_iff P y h coin s a).mp found
    exact ⟨accepted,a.path,a.rank,a.bit,a.control,tag,a.report,a.compatible⟩
  · rintro ⟨rfl,a,i,b,q,rfl,ok,compatible⟩
    let result : Live P y h := ⟨a,i,b,q,ok,compatible⟩
    exact ⟨result,live_tag P y h result⟩

variable (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)

abbrev rewindRow (y : Bits (w+1)) := finishRow P (V19CHVFullSpaceNode.rewind P η hp hu y)
abbrev switchRow := finishRow P (V19CHVFullSpaceNode.switch P η hp hu)

private theorem rewind_report_coin (y : Bits (w+1)) (h : Bits w) (s : Workspace P) :
    (rewindRow P η hp hu y).report ⟨h,true,s⟩ = none := rfl

private theorem rewind_report_blank (y : Bits (w+1)) (h : Bits w) :
    (rewindRow P η hp hu y).report ⟨h,false,none⟩ = none := rfl

theorem rewind_report_current (y : Bits (w+1)) (h : Bits w) (a : (P h).Path)
    (i : Fin ((P h).instrument.rank a)) :
    (rewindRow P η hp hu y).report ⟨h,false,some ⟨h,a,i⟩⟩ =
      ((P h).report a).map (fun (b,q) => (h,b,q)) := by
  change OwfCommit.V19CHVFullSpaceNode.getLive
    (some (h,binary P (some ⟨h,a,i⟩),liveControl P h (some ⟨h,a,i⟩))) = _
  rw [liveControl_current]
  change OwfCommit.V19CHVFullSpaceNode.getLive
    (some (h,(((P h).report a).map Prod.fst).getD false,((P h).report a).map Prod.snd)) = _
  rcases (P h).report a with _ | ⟨b,q⟩ <;> rfl

theorem rewind_incompatible_branch (y : Bits (w+1)) (h : Bits w) (s : Workspace P)
    (bad : binary P s ≠ want y h) (ρ : JointOperator d ref) :
    (rewindRow P η hp hu y).instrument.branch ⟨h,false,s⟩ ρ = 0 := by
  rw [finishRewind_branch]
  have zero (i : Fin ((V19CHVFullSpaceNode.rewind P η hp hu y).instrument.rank ⟨h,false,s⟩)) :
      (V19CHVFullSpaceNode.rewind P η hp hu y).instrument.kraus ⟨h,false,s⟩ i = 0 :=
    V19CHVIdealStrategy.rewind_incompatible_zero (rows P) η hp hu y h s i bad
  simp only [Instrument.branch,zero,map_zero,Matrix.zero_mul,Finset.sum_const_zero,
    V19CHVRetainAncilla.discardRef,Matrix.mul_zero]

theorem switch_report (z : Bits (w+1)) (a : (rewindRow P η hp hu z).Path) :
    (switchRow P η hp hu).report ⟨some z,a⟩ =
      ((rewindRow P η hp hu z).report a).map (fun (h,b,q) => (h,b,q,z)) := by
  change OwfCommit.V19CHVFullSpaceNode.getSwitched
    ((OwfCommit.V19CHVIdealStrategy.rewindReport (rows P) a).map (fun (h,b,q) => (h,b,q,z))) = _
  change _ = (OwfCommit.V19CHVFullSpaceNode.getLive (OwfCommit.V19CHVIdealStrategy.rewindReport (rows P) a)).map _
  rcases OwfCommit.V19CHVIdealStrategy.rewindReport (rows P) a with _ | ⟨h,b,_ | q⟩ <;> rfl

theorem switch_incompatible_branch (z : Bits (w+1)) (h : Bits w) (s : Workspace P)
    (bad : binary P s ≠ want z h) (ρ : JointOperator d ref) :
    (switchRow P η hp hu).instrument.branch ⟨some z,⟨h,false,s⟩⟩ ρ = 0 := by
  rw [finishSwitch_branch]
  have zero (i : Fin ((V19CHVFullSpaceNode.rewind P η hp hu z).instrument.rank ⟨h,false,s⟩)) :
      (V19CHVFullSpaceNode.rewind P η hp hu z).instrument.kraus ⟨h,false,s⟩ i = 0 :=
    V19CHVIdealStrategy.rewind_incompatible_zero (rows P) η hp hu z h s i bad
  simp only [Instrument.branch,zero,map_zero,Matrix.zero_mul,Finset.sum_const_zero,
    V19CHVRetainAncilla.discardRef,Matrix.mul_zero]

private theorem unitReference_injective : Function.Injective (@unitReference d) := by
  intro a b same
  ext i j : 1
  exact congrArg (fun ρ : JointOperator d 1 => ρ (i,0) (j,0)) same

private theorem unitReference_zero : unitReference (0 : Operator d) = 0 := rfl

private theorem rewind_incompatible_operator (y : Bits (w+1)) (h : Bits w) (s : Workspace P)
    (bad : binary P s ≠ want y h) (ρ : Operator d) :
    branchOperator (rewindRow P η hp hu y).instrument ⟨h,false,s⟩ ρ = 0 := by
  apply unitReference_injective
  rw [← unitReference_branch,unitReference_zero]
  exact rewind_incompatible_branch P η hp hu y h s bad (unitReference ρ)

private theorem switch_incompatible_operator (z : Bits (w+1)) (h : Bits w) (s : Workspace P)
    (bad : binary P s ≠ want z h) (ρ : Operator d) :
    branchOperator (switchRow P η hp hu).instrument ⟨some z,⟨h,false,s⟩⟩ ρ = 0 := by
  apply unitReference_injective
  rw [← unitReference_branch,unitReference_zero]
  exact switch_incompatible_branch P η hp hu z h s bad (unitReference ρ)

/-- The sum over the selected native row, fine outcome, and Kraus tag.
Invalid native reports and incompatible response bits contribute zero. -/
def liveSum (y : Bits (w+1)) (f : ∀ h, Live P y h → ℂ) : ℂ :=
  ∑ h : Bits w, ∑ a : (P h).Path, ∑ i : Fin ((P h).instrument.rank a),
    (checkReport P y h a i ((P h).report a) rfl).elim 0 (f h)

theorem liveSum_eq (y : Bits (w+1)) (f : ∀ h, Live P y h → ℂ) : liveSum P y f =
    ∑ h : Bits w, ∑ coin : Bool, ∑ s : Workspace P, (live P y h coin s).elim 0 (f h) := by
  unfold liveSum
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_bool]
  simp only [live_coin,Option.elim_none,Finset.sum_const_zero,zero_add]
  rw [Fintype.sum_option,Fintype.sum_sigma]
  simp only [live_blank,Option.elim_none,zero_add]
  rw [Finset.sum_eq_single h]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    rw [live_current P y h a i rfl]
  · intro g _ neq
    rw [Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro a _
    simp [live_foreign P y h g neq]
  · simp

theorem liveSum_accepted (y : Bits (w+1)) (f : ∀ h, Live P y h → ℂ) : liveSum P y f =
    ∑ h : Bits w, ∑ s : Workspace P, (live P y h false s).elim 0 (f h) := by
  rw [liveSum_eq]
  simp only [Fintype.sum_bool,live_coin,Option.elim_none,Finset.sum_const_zero,zero_add]

/-- The full-space rewind contributes the branch that leaves the native
memory after the workspace is discarded. The continuation receives its tag. -/
def rewindScore (y : Bits (w+1)) (next : ∀ h, Live P y h → Operator d → ℂ) (ρ : Operator d) : ℂ :=
  liveSum P y fun h a => next h a
    (branchOperator (rewindRow P η hp hu y).instrument ⟨h,false,some ⟨h,a.path,a.rank⟩⟩ ρ)

/-- At the switching round the recorded label is drawn by the record
instrument. The record and rewind share their workspace before discard. -/
def switchScore (next : ∀ z h, Live P z h → Operator d → ℂ) (ρ : Operator d) : ℂ :=
  ∑ z : Bits (w+1), liveSum P z fun h a => next z h a
    (branchOperator (switchRow P η hp hu).instrument ⟨some z,⟨h,false,some ⟨h,a.path,a.rank⟩⟩⟩ ρ)

private theorem live_report_sum (y : Bits (w+1)) (h : Bits w) (coin : Bool) (s : Workspace P)
    (branch : Workspace P → Operator d) (f : Option (Bits w × Bool × Q) → Operator d → ℂ)
    (abort : ∀ ρ, f none ρ = 0) (zero : ∀ z, f z 0 = 0)
    (badBranch : ∀ t, coin = false → binary P t ≠ want y h → branch t = 0) :
    f ((rewindRow P η hp hu y).report ⟨h,coin,s⟩) (branch s) =
      (live P y h coin s).elim 0 (fun a => f (some (h,a.bit,a.control)) (branch (some ⟨h,a.path,a.rank⟩))) := by
  cases coin with
  | true => simp [rewind_report_coin,abort]
  | false =>
    rcases s with _ | ⟨g,a,i⟩
    · simp [rewind_report_blank,abort]
    by_cases same : g = h
    · subst g
      rw [rewind_report_current]
      cases ok : (P h).report a with
      | none => simp [live_current P y h a i ok,checkReport,abort]
      | some x =>
        obtain ⟨b,q⟩ := x
        rw [live_current P y h a i ok]
        by_cases compatible : b = want y h
        · simp [checkReport,compatible]
        · have bit : binary P (some ⟨h,a,i⟩) = b := by
            change (((P h).report a).map Prod.fst).getD false = b
            simp [ok]
          rw [badBranch _ rfl (bit.trans_ne compatible)]
          simp [zero,checkReport,compatible]
    · have invalid : (rewindRow P η hp hu y).report ⟨h,false,some ⟨g,a,i⟩⟩ = none :=
        rewind_foreign P η hp hu y h g same a i
      rw [invalid,live_foreign P y h g same]
      exact abort _

private def scoreBranches {X : Type} (L : Program X d) (f : X → Operator d → ℂ) (ρ : Operator d) : ℂ :=
  ∑ t : L.Path, f (L.report t) (branchOperator L.instrument t ρ)

theorem rewindScore_eq (y : Bits (w+1)) (f : Option (Bits w × Bool × Q) → Operator d → ℂ)
    (abort : ∀ ρ, f none ρ = 0) (zero : ∀ z, f z 0 = 0) (ρ : Operator d) :
    rewindScore P η hp hu y (fun h a => f (some (h,a.bit,a.control))) ρ =
      scoreBranches (rewindRow P η hp hu y) f ρ := by
  rw [rewindScore,liveSum_eq,scoreBranches]
  change _ = ∑ t : Σ _ : Bits w, Bool × Workspace P, _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro coin _
  apply Finset.sum_congr rfl
  intro s _
  cases coin with
  | false =>
    exact (live_report_sum P η hp hu y h false s (fun t =>
      branchOperator (rewindRow P η hp hu y).instrument ⟨h,false,t⟩ ρ) f abort zero
      (fun t _ bad => rewind_incompatible_operator P η hp hu y h t bad ρ)).symm
  | true =>
    rw [live_coin,Option.elim_none,rewind_report_coin,abort]

theorem switchScore_eq (f : Option (Bits w × Bool × Q × Bits (w+1)) → Operator d → ℂ)
    (abort : ∀ ρ, f none ρ = 0) (zero : ∀ z, f z 0 = 0) (ρ : Operator d) :
    switchScore P η hp hu (fun z h a => f (some (h,a.bit,a.control,z))) ρ =
      scoreBranches (switchRow P η hp hu) f ρ := by
  unfold switchScore scoreBranches
  simp_rw [liveSum_eq]
  change _ = ∑ t : Σ z : Option (Bits (w+1)), (OwfCommit.V19CHVIdealStrategy.nextAfterRecord
    (rows P) η hp hu z).Path, _
  rw [Fintype.sum_sigma,Fintype.sum_option]
  let J := OwfCommit.V19CHVIdealStrategy.nextAfterRecord (rows P) η hp hu
  have aborted : (∑ t : (J none).Path,
      f ((switchRow P η hp hu).report ⟨none,t⟩)
        (branchOperator (switchRow P η hp hu).instrument ⟨none,t⟩ ρ)) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨⟩ _
    exact abort _
  refine (zero_add _).symm.trans (congrArg₂ (·+·) aborted.symm ?_)
  apply Finset.sum_congr rfl
  intro z _
  change _ = ∑ t : Σ _ : Bits w, Bool × Workspace P, _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro coin _
  apply Finset.sum_congr rfl
  intro s _
  change _ = f ((switchRow P η hp hu).report ⟨some z,⟨h,coin,s⟩⟩)
    (branchOperator (switchRow P η hp hu).instrument ⟨some z,⟨h,coin,s⟩⟩ ρ)
  rw [switch_report]
  cases coin with
  | false =>
    exact (live_report_sum P η hp hu z h false s (fun t =>
      branchOperator (switchRow P η hp hu).instrument ⟨some z,⟨h,false,t⟩⟩ ρ)
      (fun out => f (out.map (fun (h,b,q) => (h,b,q,z)))) abort (fun _ => zero _)
      (fun t _ bad => switch_incompatible_operator P η hp hu z h t bad ρ)).symm
  | true =>
    rw [live_coin,Option.elim_none,rewind_report_coin,Option.map_none,abort]

end Row

section Schedule

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)

/-- Each row is the original full-space rewind or record-then-rewind,
followed by the native workspace discard. -/
def nodes (pos w : ℕ) (q : Q) : V19CHVIdealStrategy.Node Q d pos w q :=
  ⟨rewindRow (P pos w q) η hp hu,switchRow (P pos w q) η hp hu⟩

abbrev TerminalTest (d : ℕ) (Q : Type) (r k : ℕ) := PublicTranscript r k × Q → Operator d →ₗ[ℂ] ℂ

def prependTest {r k : ℕ} (f : TerminalTest d Q (r+1) k) (row : Bits (k+r)) (b : Bool) :
    TerminalTest d Q r k := fun (t,q) => f (((row,b),t),q)

/-- Expansion through the ordinary Rewind at each remaining depth. -/
def normalScore : (r k pos : ℕ) → Bits (k+r) → Q → TerminalTest d Q r k → Operator d → ℂ
  | 0, _, _, _, q, f, ρ => f ((),q) ρ
  | r+1, k, pos, y, q, f, ρ =>
    rewindScore (P pos (k+r) q) η hp hu y (fun h a =>
      normalScore r k (pos+1) (Fin.tail y) a.control (prependTest f h a.bit)) ρ

/-- Expansion through the chosen switch, continuing at the recorded
target after that row. -/
def switchAtScore : (r k pos : ℕ) → Fin r → Bits (k+r) → Q → TerminalTest d Q r k → Operator d → ℂ
  | 0, _, _, i, _, _, _, _ => i.elim0
  | r+1, k, pos, i, y, q, f, ρ => Fin.cases
    (switchScore (P pos (k+r) q) η hp hu (fun z h a =>
      normalScore P η hp hu r k (pos+1) (Fin.tail z) a.control (prependTest f h a.bit)) ρ)
    (fun j => rewindScore (P pos (k+r) q) η hp hu y (fun h a =>
      switchAtScore r k (pos+1) j (Fin.tail y) a.control (prependTest f h a.bit)) ρ) i

def branchScore (r k pos : ℕ) (i : Fin (r+1)) (y : Bits (k+r)) (q : Q) (f : TerminalTest d Q r k)
    (ρ : Operator d) : ℂ :=
  Fin.cases (normalScore P η hp hu r k pos y q f ρ)
    (fun j => switchAtScore P η hp hu r k pos j y q f ρ) i

def chooseScore (r k pos : ℕ) (y : Bits (k+r)) (q : Q) (f : TerminalTest d Q r k)
    (ρ : Operator d) : ℂ :=
  ∑ i : Fin (r+1), ((PMF.uniformOfFintype (Fin (r+1))) i).toReal • branchScore P η hp hu r k pos i y q f ρ

variable {X Y : Type}

private def operatorScore (L : Program X d) (f : X → Operator d →ₗ[ℂ] ℂ) (ρ : Operator d) : ℂ :=
  ∑ t : L.Path, f (L.report t) (branchOperator L.instrument t ρ)

private theorem operatorScore_zero (L : Program X d) (f : X → Operator d →ₗ[ℂ] ℂ) :
    operatorScore L f 0 = 0 := by simp [operatorScore,branchOperator]

private theorem operatorScore_pure (x : X) (f : X → Operator d →ₗ[ℂ] ℂ) (ρ : Operator d) :
    operatorScore (Program.pure x d) f ρ = f x ρ := by
  have identity : branchOperator (Program.pure x d).instrument () ρ = ρ := by
    apply unitReference_injective
    rw [← unitReference_branch]
    exact InstrumentComposition.sample_branch (PMF.pure ()) () (unitReference ρ) |>.trans (by simp)
  change (∑ _ : Unit, f x (branchOperator (Program.pure x d).instrument () ρ)) = _
  simp only [identity,Fintype.sum_unique]

private theorem operatorScore_continueWith (L : Program X d) (next : X → Program Y d)
    (f : Y → Operator d →ₗ[ℂ] ℂ) (ρ : Operator d) :
    operatorScore (L.continueWith next) f ρ = scoreBranches L (fun x => operatorScore (next x) f) ρ := by
  unfold scoreBranches
  change (∑ t : Σ x : L.Path, (next (L.report x)).Path, _) = _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change f ((next (L.report x)).report y)
    (branchOperator (keepDependent L.instrument (fun t => (next (L.report t)).instrument)) ⟨x,y⟩ ρ) = _
  congr 1
  apply unitReference_injective
  simp only [← unitReference_branch,keepDependent_branch]

private theorem operatorScore_prepend {r k : ℕ} (row : Bits (k+r)) (b : Bool)
    (L : Program (Option (PublicTranscript r k × Q)) d)
    (f : TerminalTest d Q (r+1) k) (ρ : Operator d) :
    operatorScore (OwfCommit.V19CHVIdealStrategy.prepend row b L) (Option.elim · 0 f) ρ =
      operatorScore L (Option.elim · 0 (prependTest f row b)) ρ := by
  apply Finset.sum_congr rfl
  intro t _
  change (((L.report t).map (fun (t,q) => (((row,b),t),q))).elim 0 f)
    (branchOperator L.instrument t ρ) = ((L.report t).elim 0 (prependTest f row b))
      (branchOperator L.instrument t ρ)
  rcases L.report t with _ | ⟨tx,q⟩ <;> rfl

private theorem normalScore_operator (r k pos : ℕ) (y : Bits (k+r)) (q : Q)
    (f : TerminalTest d Q r k) (ρ : Operator d) :
    normalScore P η hp hu r k pos y q f ρ =
      operatorScore (normal (nodes P η hp hu) r k pos y q) (Option.elim · 0 f) ρ := by
  induction r generalizing pos q ρ with
  | zero => exact (operatorScore_pure (some ((),q)) (Option.elim · 0 f) ρ).symm
  | succ r ih =>
    rw [normalScore,normal,operatorScore_continueWith]
    let next : Option (Bits (k+r) × Bool × Q) → Program (Option (PublicTranscript (r+1) k × Q)) d
      | none => Program.pure none d
      | some (row,b,ctrl) => OwfCommit.V19CHVIdealStrategy.prepend row b
        (normal (nodes P η hp hu) r k (pos+1) (Fin.tail y) ctrl)
    let test := fun out σ => operatorScore (next out) (Option.elim · 0 f) σ
    refine Eq.trans (b := scoreBranches (rewindRow (P pos (k+r) q) η hp hu y) test ρ) ?_ ?_
    · calc
        _ = rewindScore (P pos (k+r) q) η hp hu y (fun h a => test (some (h,a.bit,a.control))) ρ := by
          apply congrArg (fun resume => rewindScore (P pos (k+r) q) η hp hu y resume ρ)
          funext h a σ
          rw [ih,← operatorScore_prepend]
        _ = _ := rewindScore_eq (P pos (k+r) q) η hp hu y test
          (by intro σ; change operatorScore (Program.pure none d) _ σ = _; rw [operatorScore_pure]; rfl)
          (fun z => operatorScore_zero (next z) _) ρ
    · apply congrArg (fun g => scoreBranches (rewindRow (P pos (k+r) q) η hp hu y) g ρ)
      funext out σ
      rcases out with _ | ⟨h,b,q'⟩ <;> rfl

private theorem switchAtScore_operator (r k pos : ℕ) (i : Fin r) (y : Bits (k+r)) (q : Q)
    (f : TerminalTest d Q r k) (ρ : Operator d) :
    switchAtScore P η hp hu r k pos i y q f ρ =
      operatorScore (switchAt (nodes P η hp hu) r k pos i y q) (Option.elim · 0 f) ρ := by
  induction r generalizing pos q ρ with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [switchAtScore,Fin.cases_zero,switchAt,Fin.cases_zero,operatorScore_continueWith]
      let next : Option (Bits (k+r) × Bool × Q × Bits (k+r+1)) →
          Program (Option (PublicTranscript (r+1) k × Q)) d
        | none => Program.pure none d
        | some (row,b,ctrl,z) => OwfCommit.V19CHVIdealStrategy.prepend row b
          (normal (nodes P η hp hu) r k (pos+1) (Fin.tail z) ctrl)
      let test := fun out σ => operatorScore (next out) (Option.elim · 0 f) σ
      refine Eq.trans (b := scoreBranches (switchRow (P pos (k+r) q) η hp hu) test ρ) ?_ ?_
      · calc
          _ = switchScore (P pos (k+r) q) η hp hu (fun z h a => test (some (h,a.bit,a.control,z))) ρ := by
            apply congrArg (fun resume => switchScore (P pos (k+r) q) η hp hu resume ρ)
            funext z h a σ
            rw [normalScore_operator,← operatorScore_prepend]
          _ = _ := switchScore_eq (P pos (k+r) q) η hp hu test
            (by intro σ; change operatorScore (Program.pure none d) _ σ = _; rw [operatorScore_pure]; rfl)
            (fun z => operatorScore_zero (next z) _) ρ
      · apply congrArg (fun g => scoreBranches (switchRow (P pos (k+r) q) η hp hu) g ρ)
        funext out σ
        rcases out with _ | ⟨h,b,q',z⟩ <;> rfl
    · rw [switchAtScore,Fin.cases_succ,switchAt,Fin.cases_succ,operatorScore_continueWith]
      let next : Option (Bits (k+r) × Bool × Q) → Program (Option (PublicTranscript (r+1) k × Q)) d
        | none => Program.pure none d
        | some (row,b,ctrl) => OwfCommit.V19CHVIdealStrategy.prepend row b
          (switchAt (nodes P η hp hu) r k (pos+1) j (Fin.tail y) ctrl)
      let test := fun out σ => operatorScore (next out) (Option.elim · 0 f) σ
      refine Eq.trans (b := scoreBranches (rewindRow (P pos (k+r) q) η hp hu y) test ρ) ?_ ?_
      · calc
          _ = rewindScore (P pos (k+r) q) η hp hu y (fun h a => test (some (h,a.bit,a.control))) ρ := by
            apply congrArg (fun resume => rewindScore (P pos (k+r) q) η hp hu y resume ρ)
            funext h a σ
            rw [ih,← operatorScore_prepend]
          _ = _ := rewindScore_eq (P pos (k+r) q) η hp hu y test
            (by intro σ; change operatorScore (Program.pure none d) _ σ = _; rw [operatorScore_pure]; rfl)
            (fun z => operatorScore_zero (next z) _) ρ
      · apply congrArg (fun g => scoreBranches (rewindRow (P pos (k+r) q) η hp hu y) g ρ)
        funext out σ
        rcases out with _ | ⟨h,b,q'⟩ <;> rfl

@[simp] theorem normalScore_zero (r k pos : ℕ) (y : Bits (k+r)) (q : Q)
    (f : TerminalTest d Q r k) : normalScore P η hp hu r k pos y q f 0 = 0 := by
  rw [normalScore_operator,operatorScore_zero]

@[simp] theorem switchAtScore_zero (r k pos : ℕ) (i : Fin r) (y : Bits (k+r)) (q : Q)
    (f : TerminalTest d Q r k) : switchAtScore P η hp hu r k pos i y q f 0 = 0 := by
  rw [switchAtScore_operator,operatorScore_zero]

/-- Restrict the terminal test to sender memory with a unit reference. -/
def nativeTest {r k : ℕ} (f : Test (Option (PublicTranscript r k × Q)) d 1) : TerminalTest d Q r k :=
  let lift : Operator d →ₗ[ℂ] JointOperator d 1 :=
    { toFun := unitReference
      map_add' := fun _ _ => rfl
      map_smul' := by intro c ρ; change unitReference (c • ρ) = c • unitReference ρ; rfl }
  fun z => (f (some z)).comp lift

private theorem operatorScore_eq_score {r k : ℕ} (L : Program (Option (PublicTranscript r k × Q)) d)
    (f : Test (Option (PublicTranscript r k × Q)) d 1) (abort : f none = 0) (ρ : Operator d) :
    operatorScore L (Option.elim · 0 (nativeTest f)) ρ = score L f (unitReference ρ) := by
  apply Finset.sum_congr rfl
  intro t _
  rw [unitReference_branch]
  cases out : L.report t <;> simp [nativeTest,abort]

theorem normalScore_eq (r k pos : ℕ) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) d 1) (abort : f none = 0) (ρ : Operator d) :
    normalScore P η hp hu r k pos y q (nativeTest f) ρ =
      score (normal (nodes P η hp hu) r k pos y q) f (unitReference ρ) := by
  rw [normalScore_operator,operatorScore_eq_score _ _ abort]

theorem switchAtScore_eq (r k pos : ℕ) (i : Fin r) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) d 1) (abort : f none = 0) (ρ : Operator d) :
    switchAtScore P η hp hu r k pos i y q (nativeTest f) ρ =
      score (switchAt (nodes P η hp hu) r k pos i y q) f (unitReference ρ) := by
  rw [switchAtScore_operator,operatorScore_eq_score _ _ abort]

theorem branchScore_eq (r k pos : ℕ) (i : Fin (r+1)) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) d 1) (abort : f none = 0) (ρ : Operator d) :
    branchScore P η hp hu r k pos i y q (nativeTest f) ρ =
      score (branch (nodes P η hp hu) r k pos i y q) f (unitReference ρ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact normalScore_eq P η hp hu r k pos y q f abort ρ
  · exact switchAtScore_eq P η hp hu r k pos j y q f abort ρ

theorem chooseScore_eq (r k pos : ℕ) (y : Bits (k+r)) (q : Q)
    (f : Test (Option (PublicTranscript r k × Q)) d 1) (abort : f none = 0) (ρ : Operator d) :
    chooseScore P η hp hu r k pos y q (nativeTest f) ρ =
      score (choose (nodes P η hp hu) r k pos y q) f (unitReference ρ) := by
  simp only [chooseScore,choose,score_draw_continueWith,branchScore_eq P η hp hu r k pos _ y q f abort ρ]

end Schedule

section History

open V19CHVGlobalPadding V19CHVHistoryRouter V19CHVHistoryAdvance V19CHVStoppedHistory

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)

/-- A contributing schedule path writes the actual native fine report
to the history bank. No rejected coin or incompatible bit has a step. -/
def Live.step {m k pos : ℕ} {q : Q} {y : Bits (k+m+1)} {h : Bits (k+m)}
    (a : Live (P pos (k+m) q) y h) : Step P (k := k) (m+1) pos q :=
  .row m pos q h a.path a.rank a.bit a.control a.report

@[simp] theorem Live.step_next {m k pos : ℕ} {q : Q} {y : Bits (k+(m+1)+1)} {h : Bits (k+(m+1))}
    (a : Live (P pos (k+(m+1)) q) y h) :
    (a.step P).successor P = some (.next (m+1) k pos q h a.path a.bit a.control a.report
      (.here m k (pos+1) a.control)) := rfl

@[simp] theorem Live.step_last {k pos : ℕ} {q : Q} {y : Bits (k+0+1)} {h : Bits (k+0)}
    (a : Live (P pos (k+0) q) y h) : (a.step P).successor P = none := rfl

theorem Live.encoded_final {r k p pos : ℕ} {q ctrl : Q} {y : Bits (k+0+1)} {h : Bits (k+0)}
    (a : Live (P pos (k+0) ctrl) y h) (C : Context P (r := r) (k := k) (p := p) (q := q) 1 pos ctrl)
    (bank : Bank (Slot P r k p q)) :
    let last := Complete.next 0 pos ctrl h a.path a.bit a.control a.report (.done (pos+1) a.control)
    last.encoded P ((a.step P).write P C bank) C :=
  finalPath_encoded P bank C (a.step P) (a.step_last P)

end History

section Native

open V19CHVGlobalPadding V19CHVPrefixExecution V19OperationalPooledCHV V19PublicKey
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {nativeNormal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n nativeNormal sign accuracy b)
  (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (pick : Pick X) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)

theorem selected_nodes : nodes (selectedRows X c j pick) η hp hu =
    V19CHVFullSpaceNode.nativeNode X c j pick η hp hu := rfl

end Native

end
end OwfCommit.V19CHVNativeSchedule
