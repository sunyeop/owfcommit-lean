import OwfCommit.Recording.RecorderFirstOccurrence
import OwfCommit.Recording.RootRepairBudget

/-! The disturbance comparison uses the original coarse recorder. The
grouped partition is evaluated at each unnormalized pre-estimate prefix. -/
namespace OwfCommit.RecorderRepairCost

open ClassicalInteraction InstrumentComposition RecorderInstrument RecorderMarginals RecordingCoverage
open scoped Classical ComplexOrder

noncomputable section

variable {C Ω E A : Type} [Fintype C] [Fintype Ω] [Fintype E] [Fintype A] [DecidableEq A] {d r : ℕ}

def keep (S : Finset A) : Option A → Bool
  | none => true
  | some a => decide (a ∈ S)

def outsideLabel (S : Finset A) (out : Option A) : Prop :=
  ∃ a, out = some a ∧ a ∉ S

omit [Fintype A] in
private theorem outside_iff_not_keep (S : Finset A) (a : Option A) :
    outsideLabel S a ↔ keep S a = false := by
  cases a <;> simp [outsideLabel, keep]

def groupedLabels (S : Finset A) : Finset (Option (Option A)) :=
  insert none (insert (some none) (S.image fun a => some (some a)))

omit [Fintype A] in
theorem groupedLabel_mem (S : Finset A) (a : Option A) :
    GroupedRepair.group (keep S) a ∈ groupedLabels S := by
  cases a with
  | none => simp [GroupedRepair.group, keep, groupedLabels]
  | some a =>
    by_cases ha : a ∈ S
    · have h : some (some a) ∈ S.image (fun b => some (some b)) := Finset.mem_image.mpr ⟨a,ha,rfl⟩
      simp [GroupedRepair.group, keep, groupedLabels, ha, h]
    · simp [GroupedRepair.group, keep, groupedLabels, ha]

omit [Fintype A] in
theorem groupedLabels_card (S : Finset A) : (groupedLabels S).card ≤ S.card + 2 := by
  unfold groupedLabels
  have h₁ := Finset.card_insert_le (none : Option (Option A))
    (insert (some none) (S.image fun a => some (some a)))
  have h₂ := Finset.card_insert_le (some (none : Option A)) (S.image fun a => some (some a))
  have h₃ := Finset.card_image_le (s := S) (f := fun a => some (some a))
  omega

/-- The two measurements call the same repair procedure with the observed
    projector. The actual cycle equation is an operator identity. -/
structure Program (P : C → Plan Ω E A d) where
  gate : C → Ω → Matrix.unitaryGroup (Fin d) ℂ
  read : C → Ω → Fin d → Option A
  fix : C → Ω → E → Operator d → Instrument Unit d
  guess : C → Ω → Instrument Bool d
  cycle : ∀ c ω e a {r : ℕ} (ρ : JointOperator d r),
    ((P c).cycle ω).branch (e,a) ρ = GroupedRepair.repaired (gate c ω) (read c ω)
      (fix c ω e) a (((P c).estimate ω).branch e ρ)
  trialTrace : ∀ c ω a {r : ℕ} (ρ : JointOperator d r),
    (((P c).trial ω).branch a ρ).trace =
      ((GroupedRepair.measure (gate c ω) (read c ω)).branch a ρ).trace

/-- The actual basis measurement, reversal and projector-controlled repair. -/
def basisPlan {B : Type} [Fintype B] [DecidableEq B]
    (root : C → Instrument Ω d) (estimate : C → Ω → Instrument E d)
    (gate : C → Ω → Matrix.unitaryGroup (Fin d) ℂ) (read : C → Ω → Fin d → Option B)
    (coarse : Option B → Option A) (fix : C → Ω → E → Operator d → Instrument Unit d)
    (c : C) : Plan Ω E A d :=
  Plan.ofBasisTrials (root c) (estimate c) (gate c) (read c) coarse
    (fun ω e a => fix c ω e (GroupedRepair.projector (gate c ω) (coarse ∘ read c ω) a))

def Program.ofBasis {B : Type} [Fintype B] [DecidableEq B]
    (root : C → Instrument Ω d) (estimate : C → Ω → Instrument E d)
    (gate : C → Ω → Matrix.unitaryGroup (Fin d) ℂ) (read : C → Ω → Fin d → Option B)
    (coarse : Option B → Option A) (fix : C → Ω → E → Operator d → Instrument Unit d)
    (guess : C → Ω → Instrument Bool d) : Program (basisPlan root estimate gate read coarse fix) where
  gate := gate
  read c ω := coarse ∘ read c ω
  fix := fix
  guess := guess
  cycle := by
    intro c ω e a r ρ
    exact Plan.ofBasisTrials_cycle (root c) (estimate c) (gate c) (read c) coarse _ ω e a ρ
  trialTrace := by
    intro c ω a r ρ
    exact preparedRead_trace (gate c ω) _ a ρ

def success (I : Instrument Bool d) (ρ : JointOperator d r) : ℝ := (I.branch true ρ).trace.re

def groupedSuccess {P : C → Plan Ω E A d} (R : Program P) (S : C → Ω → Finset A)
    (c : C) (ω : Ω) (ρ : JointOperator d r) : ℝ :=
  ∑ e, GroupedRepair.score (R.gate c ω) (GroupedRepair.group (keep (S c ω)) ∘ R.read c ω)
    (R.fix c ω e) (R.guess c ω) (((P c).estimate ω).branch e ρ)

/-- The CMSZ estimate is used on the actual input to a cycle, before estimating.
    It charges the local rate against that prefix's original trace. -/
structure GroupedBound {P : C → Plan Ω E A d} (R : Program P) (S : C → Ω → Finset A) (r : ℕ) where
  rate : C → Ω → ℝ
  rate_nonneg : ∀ c ω, 0 ≤ rate c ω
  cmsz : ∀ c ω (ρ : JointOperator d r), ρ.PosSemidef →
    success (R.guess c ω) ρ - groupedSuccess R S c ω ρ ≤ rate c ω * ρ.trace.re

def cycleOutside (P : Plan Ω E A d) (S : Finset A) (ω : Ω) (ρ : JointOperator d r) : ℝ :=
  ∑ e : E, ∑ a : Option A, if outsideLabel S a then
    ((P.trial ω).branch a ((P.estimate ω).branch e ρ)).trace.re else 0

omit [Fintype C] in
private theorem cycle_loss_at {P : C → Plan Ω E A d} {R : Program P} {S : C → Ω → Finset A}
    (c : C) (ω : Ω) (ρ : JointOperator d r) (hρ : ρ.PosSemidef) (rate : ℝ)
    (cmsz : success (R.guess c ω) ρ - groupedSuccess R S c ω ρ ≤ rate * ρ.trace.re) :
    success (R.guess c ω) ρ - ∑ z : E × Option A,
      success (R.guess c ω) (((P c).cycle ω).branch z ρ) ≤
      rate * ρ.trace.re + cycleOutside (P c) (S c ω) ω ρ := by
  let fineScore (e : E) := GroupedRepair.score (R.gate c ω) (R.read c ω) (R.fix c ω e)
    (R.guess c ω) (((P c).estimate ω).branch e ρ)
  let groupedScore (e : E) := GroupedRepair.score (R.gate c ω)
    (GroupedRepair.group (keep (S c ω)) ∘ R.read c ω) (R.fix c ω e)
    (R.guess c ω) (((P c).estimate ω).branch e ρ)
  have actual : (∑ z : E × Option A, success (R.guess c ω) (((P c).cycle ω).branch z ρ)) =
      ∑ e, fineScore e := by
    simp only [Fintype.sum_prod_type, R.cycle]
    rfl
  have localBound (e : E) : groupedScore e - fineScore e ≤ ∑ a,
      if outsideLabel (S c ω) a then
        (((P c).trial ω).branch a (((P c).estimate ω).branch e ρ)).trace.re else 0 := by
    refine (GroupedRepair.grouped_loss (R.gate c ω) (R.read c ω) (keep (S c ω)) (R.fix c ω e)
      (R.guess c ω) _ (((P c).estimate ω).branch_pos e hρ)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro a _
    rw [outside_iff_not_keep, R.trialTrace]
    cases keep (S c ω) a <;> simp
  rw [actual]
  calc
    _ = (success (R.guess c ω) ρ - groupedSuccess R S c ω ρ) +
        ∑ e, (groupedScore e - fineScore e) := by
      rw [Finset.sum_sub_distrib]
      change _ = (success (R.guess c ω) ρ - ∑ e, groupedScore e) + _
      ring
    _ ≤ _ := add_le_add cmsz (Finset.sum_le_sum fun e _ => localBound e)

omit [Fintype C] in
theorem cycle_loss {P : C → Plan Ω E A d} {R : Program P} {S : C → Ω → Finset A}
    (B : GroupedBound R S r) (c : C) (ω : Ω) (ρ : JointOperator d r) (hρ : ρ.PosSemidef) :
    success (R.guess c ω) ρ - ∑ z : E × Option A,
      success (R.guess c ω) (((P c).cycle ω).branch z ρ) ≤
      B.rate c ω * ρ.trace.re + cycleOutside (P c) (S c ω) ω ρ :=
  cycle_loss_at c ω ρ hρ _ (B.cmsz c ω ρ hρ)

omit [DecidableEq A] in
private theorem sum_tail_cycle (P : Plan Ω E A d) (ω : Ω) (j : ℕ)
    (ρ : JointOperator d r) (f : JointOperator d r → ℝ) :
    (∑ h : History E A (j+1), f ((P.runCycles ω (j+1)).branch h ρ)) =
      ∑ h : History E A j, ∑ z : E × Option A, f ((P.cycle ω).branch z ((P.runCycles ω j).branch h ρ)) := by
  induction j generalizing ρ with
  | zero =>
    change (∑ z : (E × Option A) × Unit, f ((P.runCycles ω 1).branch z ρ)) =
      ∑ _ : Unit, ∑ z : E × Option A, f ((P.cycle ω).branch z ((P.runCycles ω 0).branch () ρ))
    rw [Fintype.sum_prod_type]
    simp only [P.prefix_zero_branch, Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro z _
    exact congrArg f ((P.prefix_succ_branch ω 0 z () ρ).trans (P.prefix_zero_branch ω _))
  | succ j ih =>
    change (∑ z : (E × Option A) × History E A (j+1), f ((P.runCycles ω (j+2)).branch z ρ)) =
      ∑ z : (E × Option A) × History E A j, ∑ a : E × Option A,
        f ((P.cycle ω).branch a ((P.runCycles ω (j+1)).branch z ρ))
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    simp only [P.prefix_succ_branch]
    exact ih ((P.cycle ω).branch z ρ)

variable {T : ℕ}

/-- The expectation over source-stop and root transcript blocks. Every block
    already includes the original source-log probability. -/
def atRoot (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (f : C → Ω → JointOperator d r → ℝ) : ℝ :=
  (∑ t : Fin T, ∑ c, ∑ ω, f c ω ((P c).root.branch ω (Q.block t c))) / (T : ℝ)

omit [DecidableEq A] in
private theorem atRoot_mono (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (f g : C → Ω → JointOperator d r → ℝ)
    (h : ∀ c ω (ρ : JointOperator d r), ρ.PosSemidef → f c ω ρ ≤ g c ω ρ) :
    atRoot Q P f ≤ atRoot Q P g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ω _ =>
    h c ω _ ((P c).root.branch_pos ω (Q.block_pos t c))

def prefixScore (Q : Checkpoints C T d r) {P : C → Plan Ω E A d} (R : Program P) (j : ℕ) : ℝ :=
  atRoot Q P fun c ω ρ => ∑ h : History E A j, success (R.guess c ω) (((P c).runCycles ω j).branch h ρ)

def cycleCost (Q : Checkpoints C T d r) {P : C → Plan Ω E A d} {R : Program P}
    {S : C → Ω → Finset A} (B : GroupedBound R S r) : ℝ :=
  atRoot Q P fun c ω ρ => B.rate c ω * ρ.trace.re

theorem cycleCost_nonneg (Q : Checkpoints C T d r) {P : C → Plan Ω E A d} {R : Program P}
    {S : C → Ω → Finset A} (B : GroupedBound R S r) : 0 ≤ cycleCost Q B := by
  unfold cycleCost atRoot
  exact div_nonneg (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (B.rate_nonneg c ω)
      (Complex.nonneg_iff.mp ((P c).root.branch_pos ω (Q.block_pos t c)).trace_nonneg).1) (Nat.cast_nonneg _)

def outsideAt (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (S : C → Ω → Finset A) (j : ℕ) : ℝ :=
  atRoot Q P fun c ω ρ => ∑ h : History E A j,
    cycleOutside (P c) (S c ω) ω (((P c).runCycles ω j).branch h ρ)

theorem prefix_step (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} (B : GroupedBound R S r) (j : ℕ) :
    prefixScore Q R j - prefixScore Q R (j+1) ≤ cycleCost Q B + outsideAt Q P S j := by
  have step (c : C) (ω : Ω) (ρ : JointOperator d r) (hρ : ρ.PosSemidef) :
      (∑ h : History E A j, success (R.guess c ω) (((P c).runCycles ω j).branch h ρ)) -
          (∑ h : History E A (j+1), success (R.guess c ω) (((P c).runCycles ω (j+1)).branch h ρ)) ≤
        B.rate c ω * ρ.trace.re + ∑ h : History E A j,
          cycleOutside (P c) (S c ω) ω (((P c).runCycles ω j).branch h ρ) := by
    rw [sum_tail_cycle, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun h _ => cycle_loss B c ω _ (((P c).runCycles ω j).branch_pos h hρ)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, Instrument.sum_branch_trace]
  have h := atRoot_mono Q P _ _ step
  simpa only [prefixScore, cycleCost, outsideAt, atRoot, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sub_div, add_div] using h

omit [DecidableEq A] in
private theorem slot_outside (P : Plan Ω E A d) (S : Finset A) (ω : Ω) (W : ℕ) (j : Fin W)
    (ρ : JointOperator d r) :
    (∑ h : History E A j.val, cycleOutside P S ω ((P.runCycles ω j.val).branch h ρ)) =
      scoreMass (P.runCycles ω W) ρ (fun h => if outsideLabel S (History.record W h j).2 then 1 else 0) := by
  let f (z : History E A j.val × E × Option A) : ℝ := if outsideLabel S z.2.2 then 1 else 0
  calc
    _ = scoreMass (P.lookaheadAt ω j.val) ρ f := by
      unfold cycleOutside scoreMass
      simp only [Fintype.sum_prod_type, P.lookaheadAt_branch, P.terminal_branch, f]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : outsideLabel S a <;> simp [ha]
    _ = scoreMass (P.runCycles ω W) ρ (fun h => f (atPrefixRecord W j h)) :=
      (joint_prefix_score P ω W j ρ f).symm
    _ = _ := by simp only [f, RecorderFirstOccurrence.atPrefixRecord_here]

omit [DecidableEq A] in
theorem outsideAt_eq_decorated {X : Type} [Fintype X]
    (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (S : C → Ω → Finset A)
    {W : ℕ} (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A) (j : Fin W) :
    outsideAt Q P S j.val = ∑ z : DecoratedRootPath C Ω E A X T W,
      if Outside (S z.1.2.1 z.1.2.2.1) (rootTrial z) j then decoratedWeight Q P fine forget z else 0 := by
  classical
  calc
    _ = ∑ z : RootPath C Ω E A T W,
        if outsideLabel (S z.2.1 z.2.2.1) (History.record W z.2.2.2 j).2 then
          liveWeight Q (fun c => (P c).virtual W) z else 0 := by
      unfold outsideAt atRoot
      simp only [slot_outside (W := W), Fintype.sum_prod_type, Fintype.sum_sigma, scoreMass, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun h _ => ?_
      by_cases ha : outsideLabel (S c ω) (History.record W h j).2 <;>
        simp [ha, liveWeight, (P c).virtual_branch]
    _ = _ := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      change _ = ∑ a : Fin W → Option X,
        if outsideLabel (S z.2.1 z.2.2.1) (History.record W z.2.2.2 j).2 then
          decoratedWeight Q P fine forget (z,a) else 0
      by_cases h : outsideLabel (S z.2.1 z.2.2.1) (History.record W z.2.2.2 j).2
      ·
        simpa only [h, ite_true] using (decorated_coarse Q P fine forget z).symm
      · simp [h]

omit [DecidableEq A] in
/-- A rate depending only on the saved source checkpoint and root transcript can
    be averaged on the same decorated virtual law as the root candidate count. -/
theorem atRoot_rate_eq_decorated {X : Type} [Fintype X]
    (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (g : C → Ω → ℝ) (W : ℕ)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A) :
    atRoot Q P (fun c ω ρ => g c ω * ρ.trace.re) =
      ∑ z : DecoratedRootPath C Ω E A X T W, decoratedWeight Q P fine forget z * g z.1.2.1 z.1.2.2.1 := by
  calc
    _ = ∑ z : RootPath C Ω E A T W,
        liveWeight Q (fun c => (P c).virtual W) z * g z.2.1 z.2.2.1 := by
      simp only [atRoot, Fintype.sum_prod_type, Fintype.sum_sigma, liveWeight,
        Plan.virtual_branch, div_mul_eq_mul_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun ω _ => ?_
      rw [← Finset.sum_div, ← Finset.sum_mul, ← Complex.re_sum, Instrument.sum_branch_trace, mul_comm]
    _ = _ := (decorated_mean_coarse Q P W fine forget (fun z => g z.2.1 z.2.2.1)).symm

omit [DecidableEq A] in
theorem decorated_total {X : Type} [Fintype X] (Q : Checkpoints C T d r)
    (P : C → Plan Ω E A d) (W : ℕ) (fine : C → Ω → Instrument (Option X) d)
    (forget : Option X → Option A) :
    (∑ z : DecoratedRootPath C Ω E A X T W, decoratedWeight Q P fine forget z) =
      (∑ t : Fin T, ∑ c, (Q.block t c).trace.re) / (T : ℝ) := by
  calc
    _ = atRoot Q P (fun _ _ ρ => ρ.trace.re) := by
      simpa only [one_mul, mul_one] using
        (atRoot_rate_eq_decorated Q P (fun _ _ => 1) W fine forget).symm
    _ = _ := by
      unfold atRoot
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro c _
      rw [← Complex.re_sum, Instrument.sum_branch_trace]

omit [DecidableEq A] in
/-- The affine grouped-repair rate is paid according to the original root
    candidate mean. Failure and the one outside group account for `+2`. -/
theorem atRoot_rate_affine {X : Type} [Fintype X]
    (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (S : C → Ω → Finset A) (rate : C → Ω → ℝ) {W : ℕ}
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    {base slope count : ℝ} (hbase : 0 ≤ base) (hslope : 0 ≤ slope)
    (hRate : ∀ c ω, rate c ω ≤ base + slope * ((S c ω).card + 2))
    (total : (∑ z : DecoratedRootPath C Ω E A X T W, decoratedWeight Q P fine forget z) ≤ 1)
    (mean : (∑ z : DecoratedRootPath C Ω E A X T W,
        decoratedWeight Q P fine forget z * (S z.1.2.1 z.1.2.2.1).card) ≤ count) :
    atRoot Q P (fun c ω ρ => rate c ω * ρ.trace.re) ≤ base + slope * (count+2) := by
  let p : DecoratedRootPath C Ω E A X T W → ℝ := decoratedWeight Q P fine forget
  have hp (z : DecoratedRootPath C Ω E A X T W) : 0 ≤ p z :=
    mul_nonneg (liveWeight_nonneg Q (fun c => (P c).virtual W) z.1)
      (Finset.prod_nonneg fun j _ => fineConditional_nonneg Q P fine forget z.1 j (z.2 j))
  rw [atRoot_rate_eq_decorated Q P rate W fine forget]
  calc
    _ ≤ ∑ z, p z * (base + slope * ((S z.1.2.1 z.1.2.2.1).card + 2)) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hRate z.1.2.1 z.1.2.2.1) (hp z)
    _ = (base + 2*slope) * ∑ z, p z + slope * (∑ z, p z * (S z.1.2.1 z.1.2.2.1).card) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_left total (show 0 ≤ base + 2*slope by positivity)
      have hm := mul_le_mul_of_nonneg_left mean hslope
      dsimp only [p]
      linarith only [ht, hm]

theorem cycleCost_affine {X : Type} [Fintype X]
    (Q : Checkpoints C T d r) {P : C → Plan Ω E A d} {R : Program P}
    {S : C → Ω → Finset A} (B : GroupedBound R S r) {W : ℕ}
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    {base slope count : ℝ} (hbase : 0 ≤ base) (hslope : 0 ≤ slope)
    (hRate : ∀ c ω, B.rate c ω ≤ base + slope * ((S c ω).card + 2))
    (total : (∑ z : DecoratedRootPath C Ω E A X T W, decoratedWeight Q P fine forget z) ≤ 1)
    (mean : (∑ z : DecoratedRootPath C Ω E A X T W,
        decoratedWeight Q P fine forget z * (S z.1.2.1 z.1.2.2.1).card) ≤ count) :
    cycleCost Q B ≤ base + slope * (count+2) :=
  atRoot_rate_affine Q P S B.rate fine forget hbase hslope hRate total mean

omit [DecidableEq A] in
theorem outsideAt_nonneg (Q : Checkpoints C T d r) (P : C → Plan Ω E A d)
    (S : C → Ω → Finset A) (j : ℕ) : 0 ≤ outsideAt Q P S j := by
  unfold outsideAt atRoot cycleOutside
  refine div_nonneg (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun h _ =>
      Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun a _ => ?_) (Nat.cast_nonneg _)
  split
  · have hp := (P c).root.branch_pos ω (Q.block_pos t c)
    have hh := ((P c).runCycles ω j).branch_pos h hp
    have he := ((P c).estimate ω).branch_pos e hh
    exact (Complex.nonneg_iff.mp (((P c).trial ω).branch_pos a he).trace_nonneg).1
  · exact le_rfl

/-- Score when no more than the given number of cycles are allowed. Sampling
    the original stop independently freezes every earlier stopping history. -/
def stoppedPrefixScore (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (W j : ℕ) : ℝ :=
  (∑ u : Fin W, prefixScore Q R (min j u.val)) / (W : ℝ)

theorem stoppedPrefix_zero (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) {W : ℕ} (hW : 0 < W) : stoppedPrefixScore Q R W 0 = prefixScore Q R 0 := by
  have h : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  simp only [stoppedPrefixScore, Nat.zero_min, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ h]

theorem stoppedPrefix_last (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (W : ℕ) : stoppedPrefixScore Q R W (W-1) =
      (∑ u : Fin W, prefixScore Q R u.val) / (W : ℝ) := by
  unfold stoppedPrefixScore
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [min_eq_right (by have := u.isLt; omega)]

private theorem stoppedPrefix_step_with (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} (W j : ℕ) (hW : 0 < W) {cost : ℝ} (nonneg : 0 ≤ cost)
    (step : prefixScore Q R j - prefixScore Q R (j+1) ≤ cost) :
    stoppedPrefixScore Q R W j - stoppedPrefixScore Q R W (j+1) ≤
      cost := by
  unfold stoppedPrefixScore
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr
  calc
    _ ≤ ∑ _u : Fin W, cost := by
      apply Finset.sum_le_sum
      intro u _
      by_cases h : u.val ≤ j
      · rw [min_eq_right h, min_eq_right (by omega : u.val ≤ j+1), sub_self]
        exact nonneg
      · rw [min_eq_left (by omega : j ≤ u.val), min_eq_left (by omega : j+1 ≤ u.val)]
        exact step
    _ = _ := by simp [mul_comm]

theorem stoppedPrefix_step (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} (B : GroupedBound R S r) (W j : ℕ) (hW : 0 < W) :
    stoppedPrefixScore Q R W j - stoppedPrefixScore Q R W (j+1) ≤
      cycleCost Q B + outsideAt Q P S j :=
  stoppedPrefix_step_with Q W j hW (add_nonneg (cycleCost_nonneg Q B) (outsideAt_nonneg Q P S j))
    (prefix_step Q B j)

/-- Supply the repair term in the recording budget using actual prefix scores
    and the original coarse outside-event marginal. -/
def toSteps {X : Type} [Fintype X] (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} (B : GroupedBound R S r)
    {W : ℕ} (hW : 0 < W) (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    {s loss repairCost : ℝ} (sourceCost finalEstimateCost : ℝ)
    (schedule : sourceCost + ((W-1 : ℕ) : ℝ) * cycleCost Q B + finalEstimateCost ≤ repairCost)
    (scoreLoss : loss ≤ s * (sourceCost +
      (stoppedPrefixScore Q R W 0 - stoppedPrefixScore Q R W (W-1)) + finalEstimateCost)) :
    RepairSteps (decoratedWeight (W := W) Q P fine forget)
      (fun z => S z.1.2.1 z.1.2.2.1) rootTrial s loss repairCost where
  score := stoppedPrefixScore Q R W
  sourceCost := sourceCost
  cycleCost := cycleCost Q B
  finalEstimateCost := finalEstimateCost
  step j := by
    have h := stoppedPrefix_step Q B W j.val hW
    rw [← outsideAt_eq_decorated Q P S fine forget (rootCycleSlot j)]
    exact h
  schedule := schedule
  scoreLoss := scoreLoss

/-- Score observed after the final estimate on the actual stopped recorder. -/
def liveStoppedScore (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (W : ℕ) [NeZero W] : ℝ :=
  (∑ t : Fin T, ∑ c, ∑ z : StoppedOutcome Ω E A W,
    success (R.guess c z.1) (((P c).liveStopped W).branch z (Q.block t c))) / (T : ℝ)

def prefixEstimatedScore (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (j : ℕ) : ℝ :=
  atRoot Q P fun c ω ρ => ∑ h : History E A j, ∑ e : E,
    success (R.guess c ω) (((P c).estimate ω).branch e (((P c).runCycles ω j).branch h ρ))

theorem liveStoppedScore_eq (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (W : ℕ) [NeZero W] : liveStoppedScore Q R W =
      (∑ u : Fin W, prefixEstimatedScore Q R u.val) / (W : ℝ) := by
  let f (t : Fin T) (c : C) (u : Fin W) (ω : Ω) : ℝ := ∑ h : History E A u.val, ∑ e : E,
    success (R.guess c ω) (((P c).estimate ω).branch e
      (((P c).runCycles ω u.val).branch h ((P c).root.branch ω (Q.block t c))))
  have fixed (t : Fin T) (c : C) :
      (∑ z : StoppedOutcome Ω E A W, success (R.guess c z.1) (((P c).liveStopped W).branch z (Q.block t c))) =
        (∑ u, ∑ ω, f t c u ω) / (W : ℝ) := by
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_div]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (Fin W)))]
    simp only [f, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun ω _ =>
      Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun e _ => ?_
    rw [(P c).liveStopped_branch, (P c).liveStoppedAt_branch]
    simp only [success, branch_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      div_eq_mul_inv]
    ring
  calc
    _ = ((∑ t, ∑ c, ∑ u, ∑ ω, f t c u ω) / (W : ℝ)) / (T : ℝ) := by
      simp only [liveStoppedScore, fixed, Finset.sum_div]
    _ = ((∑ u, ∑ t, ∑ c, ∑ ω, f t c u ω) / (T : ℝ)) / (W : ℝ) := by
      rw [div_div, div_div, mul_comm (W : ℝ)]
      congr 1
      calc
        (∑ t, ∑ c, ∑ u, ∑ ω, f t c u ω) = ∑ t, ∑ u, ∑ c, ∑ ω, f t c u ω :=
          Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = _ := by simp only [prefixEstimatedScore, atRoot, f, Finset.sum_div]

theorem finalEstimate_bound (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (W : ℕ) [NeZero W] {bound : ℝ}
    (rate : C → Ω → ℝ)
    (localEstimate : ∀ c ω (ρ : JointOperator d r), ρ.PosSemidef →
      success (R.guess c ω) ρ - ∑ e : E,
        success (R.guess c ω) (((P c).estimate ω).branch e ρ) ≤ rate c ω * ρ.trace.re)
    (budget : atRoot Q P (fun c ω ρ => rate c ω * ρ.trace.re) ≤ bound) :
    stoppedPrefixScore Q R W (W-1) - liveStoppedScore Q R W ≤ bound := by
  have h (j : ℕ) : prefixScore Q R j - prefixEstimatedScore Q R j ≤ bound := by
    have hlocal (c : C) (ω : Ω) (ρ : JointOperator d r) (hp : ρ.PosSemidef) :
        (∑ h : History E A j, success (R.guess c ω) (((P c).runCycles ω j).branch h ρ)) -
          (∑ h : History E A j, ∑ e : E, success (R.guess c ω)
            (((P c).estimate ω).branch e (((P c).runCycles ω j).branch h ρ))) ≤ rate c ω * ρ.trace.re := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_le_sum fun h _ => localEstimate c ω _ (((P c).runCycles ω j).branch_pos h hp)).trans_eq ?_
      rw [← Finset.mul_sum, ← Complex.re_sum, Instrument.sum_branch_trace]
    have step := (atRoot_mono Q P _ _ hlocal).trans budget
    simpa only [prefixScore, prefixEstimatedScore, atRoot, Finset.sum_sub_distrib, sub_div] using step
  rw [stoppedPrefix_last, liveStoppedScore_eq, ← sub_div, ← Finset.sum_sub_distrib]
  have hW : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  apply (div_le_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr
  calc
    _ ≤ ∑ _u : Fin W, bound := Finset.sum_le_sum (fun u _ => h u.val)
    _ = _ := by simp [mul_comm]

/-- The final score is computed from the actual stopping instrument. Source
    preparation and the terminal estimate have their own local loss bounds. -/
def toStepsOfEndpoints {X : Type} [Fintype X] (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} (B : GroupedBound R S r)
    {W : ℕ} [NeZero W] (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    {s loss repairCost : ℝ} (hs : 0 ≤ s) (original sourceCost finalEstimateCost : ℝ)
    (sourceLoss : original - prefixScore Q R 0 ≤ sourceCost)
    (estimateLoss : stoppedPrefixScore Q R W (W-1) - liveStoppedScore Q R W ≤ finalEstimateCost)
    (schedule : sourceCost + ((W-1 : ℕ) : ℝ) * cycleCost Q B + finalEstimateCost ≤ repairCost)
    (scaledLoss : loss ≤ s * (original - liveStoppedScore Q R W)) :
    RepairSteps (decoratedWeight (W := W) Q P fine forget)
      (fun z => S z.1.2.1 z.1.2.2.1) rootTrial s loss repairCost := by
  have hW := Nat.pos_of_ne_zero (NeZero.ne W)
  refine toSteps Q B hW fine forget sourceCost finalEstimateCost schedule (scaledLoss.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hs
  rw [stoppedPrefix_zero Q R hW]
  linarith only [sourceLoss, estimateLoss]

def prefixBlock (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (j : ℕ)
    (t : Fin T) (c : C) (ω : Ω) (h : History E A j) : JointOperator d r :=
  ((P c).runCycles ω j).branch h ((P c).root.branch ω (Q.block t c))

omit [DecidableEq A] in
private theorem prefixBlock_pos (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (j : ℕ)
    (t : Fin T) (c : C) (ω : Ω) (h : History E A j) : (prefixBlock Q P j t c ω h).PosSemidef :=
  ((P c).runCycles ω j).branch_pos h ((P c).root.branch_pos ω (Q.block_pos t c))

def weightedRate (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (rate : C → Ω → ℝ) : ℝ :=
  atRoot Q P fun c ω ρ => rate c ω * ρ.trace.re

omit [DecidableEq A] in
theorem weightedRate_nonneg (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (rate : C → Ω → ℝ)
    (h : ∀ c ω, 0 ≤ rate c ω) : 0 ≤ weightedRate Q P rate := by
  unfold weightedRate atRoot
  exact div_nonneg (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun c _ =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (h c ω)
      (Complex.nonneg_iff.mp ((P c).root.branch_pos ω (Q.block_pos t c)).trace_nonneg).1) (Nat.cast_nonneg _)

/-- Local estimates are queried only on positive original prefixes that the
    respective controller can reach. The final estimate has no trial or repair. -/
structure PrefixBounds (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    (R : Program P) (S : C → Ω → Finset A) (W : ℕ) where
  cycleRate : C → Ω → ℝ
  finalRate : C → Ω → ℝ
  cycleRate_nonneg : ∀ c ω, 0 ≤ cycleRate c ω
  cmsz : ∀ (j : Fin (W-1)) t c ω (h : History E A j.val),
    let ρ := prefixBlock Q P j.val t c ω h
    0 < ρ.trace.re → success (R.guess c ω) ρ - groupedSuccess R S c ω ρ ≤ cycleRate c ω * ρ.trace.re
  estimate : ∀ (j : Fin W) t c ω (h : History E A j.val),
    let ρ := prefixBlock Q P j.val t c ω h
    0 < ρ.trace.re → success (R.guess c ω) ρ - ∑ e : E,
      success (R.guess c ω) (((P c).estimate ω).branch e ρ) ≤ finalRate c ω * ρ.trace.re

private theorem zero_of_trace_zero {ρ : JointOperator d r} (hρ : ρ.PosSemidef) (h : ρ.trace.re = 0) :
    ρ = 0 := by
  apply hρ.trace_eq_zero_iff.mp
  apply Complex.ext
  · simpa only [Complex.zero_re] using h
  · simpa only [Complex.zero_im] using (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm

omit [DecidableEq A] in
private theorem prefixRate_bound (Q : Checkpoints C T d r) (P : C → Plan Ω E A d) (j : ℕ)
    (f g : C → Ω → JointOperator d r → ℝ) (rate : C → Ω → ℝ)
    (bound : ∀ t c ω (h : History E A j), let ρ := prefixBlock Q P j t c ω h
      f c ω ρ - g c ω ρ ≤ rate c ω * ρ.trace.re) :
    (atRoot Q P fun c ω ρ => ∑ h : History E A j, f c ω (((P c).runCycles ω j).branch h ρ)) -
      (atRoot Q P fun c ω ρ => ∑ h : History E A j, g c ω (((P c).runCycles ω j).branch h ρ)) ≤
      weightedRate Q P rate := by
  unfold weightedRate atRoot
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun ω _ => ?_
  refine (Finset.sum_le_sum fun h _ => bound t c ω h).trans_eq ?_
  simp only [prefixBlock, ← Finset.mul_sum, ← Complex.re_sum, Instrument.sum_branch_trace]

theorem prefix_step_onPrefixes (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} {W : ℕ} (D : PrefixBounds Q R S W) (j : Fin (W-1)) :
    prefixScore Q R j.val - prefixScore Q R (j.val+1) ≤
      weightedRate Q P D.cycleRate + outsideAt Q P S j.val := by
  let f (c : C) (ω : Ω) (ρ : JointOperator d r) := success (R.guess c ω) ρ
  let g (c : C) (ω : Ω) (ρ : JointOperator d r) := ∑ z : E × Option A,
    success (R.guess c ω) (((P c).cycle ω).branch z ρ)
  have hnext : (atRoot Q P fun c ω ρ => ∑ h : History E A j.val,
      g c ω (((P c).runCycles ω j.val).branch h ρ)) = prefixScore Q R (j.val+1) := by
    unfold atRoot prefixScore
    congr 1
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun ω _ => (sum_tail_cycle (P c) ω j.val _ (f c ω)).symm
  have localProof (t : Fin T) (c : C) (ω : Ω) (h : History E A j.val) :
      let ρ := prefixBlock Q P j.val t c ω h
      f c ω ρ - (g c ω ρ + cycleOutside (P c) (S c ω) ω ρ) ≤ D.cycleRate c ω * ρ.trace.re := by
    let ρ := prefixBlock Q P j.val t c ω h
    change f c ω ρ - (g c ω ρ + _) ≤ _
    have hp := prefixBlock_pos Q P j.val t c ω h
    rcases (Complex.nonneg_iff.mp hp.trace_nonneg).1.eq_or_lt with hz | hpos
    · have hzero : prefixBlock Q P j.val t c ω h = 0 := zero_of_trace_zero hp hz.symm
      have hzρ : ρ = 0 := hzero
      simp [hzero, hzρ, f, g, success, cycleOutside]
    · have h := cycle_loss_at c ω ρ hp _ (D.cmsz j t c ω h hpos)
      change f c ω ρ - g c ω ρ ≤ D.cycleRate c ω * ρ.trace.re + _ at h
      linarith only [h]
  have h := prefixRate_bound Q P j.val f (fun c ω ρ => g c ω ρ + cycleOutside (P c) (S c ω) ω ρ)
    D.cycleRate localProof
  have heq : (atRoot Q P fun c ω ρ => ∑ h : History E A j.val,
      (g c ω (((P c).runCycles ω j.val).branch h ρ) +
        cycleOutside (P c) (S c ω) ω (((P c).runCycles ω j.val).branch h ρ))) =
      prefixScore Q R (j.val+1) + outsideAt Q P S j.val := by
    rw [← hnext]
    simp only [outsideAt, atRoot, Finset.sum_add_distrib, add_div]
  rw [heq] at h
  change prefixScore Q R j.val - _ ≤ _ at h
  linarith only [h]

theorem finalEstimate_onPrefixes (Q : Checkpoints C T d r) {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} {W : ℕ} [NeZero W] (D : PrefixBounds Q R S W) :
    stoppedPrefixScore Q R W (W-1) - liveStoppedScore Q R W ≤ weightedRate Q P D.finalRate := by
  have perSlot (j : Fin W) : prefixScore Q R j.val - prefixEstimatedScore Q R j.val ≤
      weightedRate Q P D.finalRate := by
    refine prefixRate_bound Q P j.val (fun c ω => success (R.guess c ω))
      (fun c ω ρ => ∑ e : E, success (R.guess c ω) (((P c).estimate ω).branch e ρ)) D.finalRate ?_
    intro t c ω h
    let ρ := prefixBlock Q P j.val t c ω h
    change success (R.guess c ω) ρ - _ ≤ D.finalRate c ω * ρ.trace.re
    have hp := prefixBlock_pos Q P j.val t c ω h
    rcases (Complex.nonneg_iff.mp hp.trace_nonneg).1.eq_or_lt with hz | hpos
    · have hzero : prefixBlock Q P j.val t c ω h = 0 := zero_of_trace_zero hp hz.symm
      have hzρ : ρ = 0 := hzero
      simp [hzero, hzρ, success]
    · exact D.estimate j t c ω h hpos
  rw [stoppedPrefix_last, liveStoppedScore_eq, ← sub_div, ← Finset.sum_sub_distrib]
  have hW : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  apply (div_le_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr
  calc
    _ ≤ ∑ _u : Fin W, weightedRate Q P D.finalRate := Finset.sum_le_sum fun u _ => perSlot u
    _ = _ := by simp [mul_comm]

/-- Build the recording repair budget from the actual positive prefixes. -/
def toStepsOnPrefixes {X : Type} [Fintype X] {Q : Checkpoints C T d r} {P : C → Plan Ω E A d}
    {R : Program P} {S : C → Ω → Finset A} {W : ℕ} [NeZero W] (D : PrefixBounds Q R S W)
    (fine : C → Ω → Instrument (Option X) d) (forget : Option X → Option A)
    {s loss repairCost : ℝ} (hs : 0 ≤ s) (original sourceCost : ℝ)
    (sourceLoss : original - prefixScore Q R 0 ≤ sourceCost)
    (schedule : sourceCost + ((W-1 : ℕ) : ℝ) * weightedRate Q P D.cycleRate +
      weightedRate Q P D.finalRate ≤ repairCost)
    (scaledLoss : loss ≤ s * (original - liveStoppedScore Q R W)) :
    RepairSteps (decoratedWeight (W := W) Q P fine forget)
      (fun z => S z.1.2.1 z.1.2.2.1) rootTrial s loss repairCost := by
  have hW := Nat.pos_of_ne_zero (NeZero.ne W)
  refine ⟨stoppedPrefixScore Q R W, sourceCost, weightedRate Q P D.cycleRate, weightedRate Q P D.finalRate,
    ?_, schedule, ?_⟩
  · intro j
    have h := stoppedPrefix_step_with Q W j.val hW
      (add_nonneg (weightedRate_nonneg Q P D.cycleRate D.cycleRate_nonneg) (outsideAt_nonneg Q P S j.val))
      (prefix_step_onPrefixes Q D j)
    rw [← outsideAt_eq_decorated Q P S fine forget (rootCycleSlot j)]
    exact h
  · refine scaledLoss.trans (mul_le_mul_of_nonneg_left ?_ hs)
    rw [stoppedPrefix_zero Q R hW]
    linarith only [sourceLoss, finalEstimate_onPrefixes Q D]

end
end OwfCommit.RecorderRepairCost
