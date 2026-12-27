import OwfCommit.Recording.SourceRootReadout

/-!
# A common root probe after a source estimate

Earlier cycles read only coarse labels. At the stopping estimate the recorder takes a fine
reading. Projecting its tagged output gives the same branch maps as a fixed root probe
independent of the estimate.
-/
namespace OwfCommit.RecorderCommonProbe

open ClassicalInteraction InstrumentComposition RecorderInstrument RecorderMarginals
open scoped Classical ENNReal
noncomputable section

variable {Ω E A X S : Type} [Fintype Ω] [Fintype E] [Fintype A] [Fintype X] [Fintype S]
  {d r : ℕ}

/-- The private lookahead is fixed at the public context. Its program
does not take the terminal source estimate as an input. -/
def common (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (W : ℕ) [NeZero W] : Instrument (Ω × Option X) d :=
  fineProbe (W := W) (fun _ : Unit => P) (fun _ => fine) ()

/-- Use the live countdown and take one fresh fine reading at the
stopping estimate. All previous cycles still read only coarse labels. -/
def rootFinish (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (W : ℕ) [NeZero W] (ω : Ω) : Instrument (Option X) d :=
  mix (PMF.uniformOfFintype (Fin W)) fun j =>
    thenBranch (P.liveStoppedAt ω j.val) fun _ => fine ω

theorem common_branch (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d)
    (W : ℕ) [NeZero W] (ω : Ω) (x : Option X) (ρ : JointOperator d r) :
    (common P fine W).branch (ω,x) ρ =
      (rootFinish P fine W ω).branch x (P.root.branch ω ρ) := by
  unfold common fineProbe
  rw [readout_branch, Fintype.sum_sigma, Finset.sum_eq_single ω]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Prod.mk.injEq, true_and,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.lookaheadFine_branch]
    simp only [rootFinish, mix_branch, thenBranch_branch, Fintype.sum_prod_type,
      PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      P.liveStoppedAt_branch, Finset.smul_sum]
  · intro ω' _ h
    simp [h]
  · simp

/-- Run root preparation on the successful source branches only. The
source estimate is saved privately by the enclosing composition. -/
def taggedRoot (estimate : Instrument (Option S) d) (P : Plan Ω E A d) (alive : Bool) :
    Instrument (Option Ω) d :=
  SourceRootReadout.terminalProbe estimate P.root alive

theorem taggedRoot_none (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (alive : Bool) (ρ : JointOperator d r) :
    (taggedRoot estimate P alive).branch none ρ = if alive then estimate.branch none ρ else ρ :=
  SourceRootReadout.terminalProbe_none estimate P.root alive ρ

theorem taggedRoot_some (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (alive : Bool) (ω : Ω) (ρ : JointOperator d r) :
    (taggedRoot estimate P alive).branch (some ω) ρ =
      if alive then ∑ e : S, P.root.branch ω (estimate.branch (some e) ρ) else 0 :=
  SourceRootReadout.terminalProbe_some estimate P.root alive ρ ω

/-- The outer label records a halt or abort before root preparation.
A failed opening after preparation retains its root label. -/
def label : Option Ω × Option X → Option (Ω × Option X)
  | (none, _) => none
  | (some ω, x) => some (ω,x)

/-- Extend the root plan with the final source estimate. The inactive
branches carry deterministic dummy records and apply the identity channel. -/
def taggedPlan (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (dummy : E) (alive : Bool) : Plan (Option Ω) E A d where
  root := taggedRoot estimate P alive
  estimate := fun
    | none => sample (PMF.pure dummy) d
    | some ω => P.estimate ω
  trial := fun
    | none => sample (PMF.pure none) d
    | some ω => P.trial ω
  reverse := fun
    | none, _ => sample (PMF.pure ()) d
    | some ω, a => P.reverse ω a
  repair := fun
    | none, _, _ => sample (PMF.pure ()) d
    | some ω, e, a => P.repair ω e a

def taggedFine (fine : Ω → Instrument (Option X) d) : Option Ω → Instrument (Option X) d
  | none => sample (PMF.pure none) d
  | some ω => fine ω

/-- The actual fine live probe is a fineProbe of the tagged root plan. -/
def liveProbe (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W]
    (dummy : E) (alive : Bool) : Instrument (Option Ω × Option X) d :=
  common (taggedPlan estimate P dummy alive) (taggedFine fine) W

theorem liveProbe_is_fineProbe (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W] (dummy : E) (alive : Bool) :
    liveProbe estimate P fine W dummy alive =
      fineProbe (W := W) (fun _ : Unit => taggedPlan estimate P dummy alive)
        (fun _ => taggedFine fine) () := rfl

private theorem stoppedAt_some (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (dummy : E) (alive : Bool) (ω : Ω) (j : ℕ) :
    (taggedPlan estimate P dummy alive).liveStoppedAt (some ω) j = P.liveStoppedAt ω j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Plan.liveStoppedAt, ih]
    rfl

private theorem rootFinish_some (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W]
    (dummy : E) (alive : Bool) (ω : Ω) :
    rootFinish (taggedPlan estimate P dummy alive) (taggedFine fine) W (some ω) =
      rootFinish P fine W ω := by
  simp only [rootFinish, stoppedAt_some, taggedFine]

private theorem pure_branch {Y : Type} [Fintype Y] (a y : Y) (ρ : JointOperator d r) :
    (sample (PMF.pure a) d).branch y ρ = if y = a then ρ else 0 := by
  by_cases h : y = a <;> simp [sample_branch, PMF.pure_apply, h]

private def dummyHistory (dummy : E) : (j : ℕ) → History E A j
  | 0 => ()
  | j+1 => ((dummy,none),dummyHistory dummy j)

private theorem cycles_none (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (dummy : E) (alive : Bool) (j : ℕ) (h : History E A j) (ρ : JointOperator d r) :
    ((taggedPlan estimate P dummy alive).runCycles none j).branch h ρ =
      if h = dummyHistory dummy j then ρ else 0 := by
  induction j generalizing ρ with
  | zero =>
    cases h
    rw [Plan.prefix_zero_branch]
    symm
    exact ite_eq_left rfl
  | succ j ih =>
    obtain ⟨⟨e,a⟩,h⟩ := h
    have hc : ((taggedPlan estimate P dummy alive).cycle none).branch (e,a) ρ =
        if e = dummy ∧ a = none then ρ else 0 := by
      rw [Plan.cycle_branch, Plan.terminal_branch]
      by_cases he : e = dummy <;> by_cases ha : a = none <;>
        simp [taggedPlan, pure_branch, he, ha]
    have same : (((e,a),h) : History E A (j+1)) = dummyHistory dummy (j+1) ↔
        (e = dummy ∧ a = none) ∧ h = dummyHistory dummy j := by
      change ((e,a),h) = ((dummy,(none : Option A)),dummyHistory dummy j) ↔ _
      simp only [Prod.mk.injEq]
    have sameValue : (if (((e,a),h) : History E A (j+1)) = dummyHistory dummy (j+1) then ρ else 0) =
        (if (e = dummy ∧ a = none) ∧ h = dummyHistory dummy j then ρ else 0) :=
      if_congr same rfl rfl
    rw [Plan.prefix_succ_branch, hc, ih]
    calc
      _ = (if (e = dummy ∧ a = none) ∧ h = dummyHistory dummy j then ρ else 0) := by
        by_cases ok : e = dummy ∧ a = none <;> simp [ok]
      _ = _ := sameValue.symm

private theorem rootFinish_none (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W]
    (dummy : E) (alive : Bool) (x : Option X) (ρ : JointOperator d r) :
    (rootFinish (taggedPlan estimate P dummy alive) (taggedFine fine) W none).branch x ρ =
      if x = none then ρ else 0 := by
  have atSlot (j : Fin W) :
      (thenBranch ((taggedPlan estimate P dummy alive).liveStoppedAt none j.val)
        (fun _ => taggedFine fine none)).branch x ρ =
        if x = none then ρ else 0 := by
    rw [thenBranch_branch, Fintype.sum_prod_type]
    simp only [Plan.liveStoppedAt_branch, cycles_none]
    simp only [taggedPlan, taggedFine, pure_branch]
    by_cases hx : x = none <;> simp [hx]
  rw [rootFinish, mix_branch]
  simp only [atSlot, ← Finset.sum_smul, PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by exact_mod_cast (NeZero.ne W) : (W : ℝ) ≠ 0), one_smul]

theorem liveProbe_none (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W] (dummy : E) (alive : Bool)
    (x : Option X) (ρ : JointOperator d r) :
    (liveProbe estimate P fine W dummy alive).branch (none,x) ρ =
      if x = none then (taggedRoot estimate P alive).branch none ρ else 0 := by
  rw [liveProbe, common_branch, rootFinish_none]
  rfl

theorem liveProbe_some (estimate : Instrument (Option S) d) (P : Plan Ω E A d)
    (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W] (dummy : E) (alive : Bool)
    (ω : Ω) (x : Option X) (ρ : JointOperator d r) :
    (liveProbe estimate P fine W dummy alive).branch (some ω,x) ρ =
      (rootFinish P fine W ω).branch x ((taggedRoot estimate P alive).branch (some ω) ρ) := by
  rw [liveProbe, common_branch, rootFinish_some]
  rfl

/-- The tagged live execution and the common source lookahead have exactly
the same unnormalized branch after projection, on any joint input. -/
theorem readout_liveProbe_branch (estimate : Instrument (Option S) d)
    (P : Plan Ω E A d) (fine : Ω → Instrument (Option X) d) (W : ℕ) [NeZero W]
    (dummy : E) (alive : Bool) (ρ : JointOperator d r) (y : Option (Ω × Option X)) :
    (readout (liveProbe estimate P fine W dummy alive) label).branch y ρ =
      (SourceRootReadout.terminalProbe estimate (common P fine W) alive).branch y ρ := by
  cases y with
  | none =>
    have eqNone (o : Option Ω) (x : Option X) : label (o,x) = none ↔ o = none := by
      cases o <;> simp [label]
    rw [readout_branch, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [eqNone, ite_true, Option.some_ne_none, ite_false, Finset.sum_const_zero,
      add_zero, liveProbe_none, Finset.sum_ite_eq', Finset.mem_univ,
      SourceRootReadout.terminalProbe_none, taggedRoot_none]
  | some y =>
    rcases y with ⟨ω,x⟩
    have eqSome (z : Option Ω × Option X) : label z = some (ω,x) ↔ z = (some ω,x) := by
      rcases z with ⟨o,z⟩
      cases o <;> simp [label]
    simp only [readout_branch, eqSome, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      liveProbe_some, taggedRoot_some, SourceRootReadout.terminalProbe_some]
    cases alive <;> simp [branch_sum, common_branch]

end
end OwfCommit.RecorderCommonProbe
