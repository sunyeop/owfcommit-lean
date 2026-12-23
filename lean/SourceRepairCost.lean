import RecorderRepairCost

/-! The bound at the source stop is an expectation over the original logged
source execution, before the independently selected stop is observed. -/
namespace OwfCommit.SourceRepairCost

open SourceStopExecution RecorderMarginals RecorderRepairCost ClassicalInteraction InstrumentComposition
open scoped Classical ComplexOrder ENNReal

noncomputable section

def expectation {A : Type} [Fintype A] (μ : PMF A) (f : A → ℝ) : ℝ :=
  ∑ a, (μ a).toReal * f a

theorem expectation_const {A : Type} [Fintype A] (μ : PMF A) (x : ℝ) :
    expectation μ (fun _ => x) = x := by
  unfold expectation
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a),
    ← tsum_fintype (L := SummationFilter.unconditional A),
    μ.tsum_coe, ENNReal.toReal_one, one_mul]

theorem expectation_pure {A : Type} [Fintype A] (a : A) (f : A → ℝ) :
    expectation (PMF.pure a) f = f a := by
  classical
  unfold expectation
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp
  · intro b _ hb
    simp [PMF.pure_apply, hb]

theorem expectation_bind {A B : Type} [Fintype A] [Fintype B] (μ : PMF A)
    (p : A → PMF B) (f : B → ℝ) :
    expectation (μ.bind p) f = expectation μ (fun a => expectation (p a) f) := by
  have h (b : B) : (μ.bind p b).toReal = ∑ a, (μ a).toReal * (p a b).toReal := by
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    · intro a _
      exact ENNReal.mul_ne_top (μ.apply_ne_top a) ((p a).apply_ne_top b)
  unfold expectation
  simp only [h, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem expectation_map {A B : Type} [Fintype A] [Fintype B] (μ : PMF A)
    (read : A → B) (f : B → ℝ) : expectation (μ.map read) f = expectation μ (f ∘ read) := by
  change expectation (μ.bind (fun a => PMF.pure (read a))) f = _
  simp only [expectation_bind, expectation_pure]
  rfl

private theorem expectation_success (μ : PMF Bool) :
    expectation μ (fun b => if b then 1 else 0) = (μ true).toReal := by
  unfold expectation
  rw [Fintype.sum_bool]
  simp

private theorem expectation_uniform {A : Type} [Fintype A] [Nonempty A] (f : A → ℝ) :
    expectation (PMF.uniformOfFintype A) f = (∑ a, f a) / (Fintype.card A : ℝ) := by
  simp only [expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_mul]

variable {State Outcome : Type} [Fintype Outcome] {padded T : ℕ}

def nextScore (K : Kernel State Outcome padded) (score : State → ℝ)
    (s : State) (c : Fin padded) : ℝ :=
  expectation (K.draw s c) (fun o => score (K.advance s c o))

private theorem fixedTape_step (K : Kernel State Outcome padded) (start : State)
    (score : State → ℝ) (n : ℕ) (tape : Fin n → Fin padded) (j : ℕ) (hj : j+1 < n) :
    expectation (K.run start n tape) (fun out => score (K.before start tape out ⟨j+1,hj⟩)) =
      expectation (K.run start n tape) (fun out =>
        nextScore K score (K.before start tape out ⟨j,by omega⟩) (tape ⟨j,by omega⟩)) := by
  induction n generalizing start j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      have hn : 0 < n := by omega
      let _ := NeZero.of_pos hn
      have cur : (⟨0,by omega⟩ : Fin (n+1)) = 0 := rfl
      have nxt : (⟨0+1,hj⟩ : Fin (n+1)) = (⟨0,hn⟩ : Fin n).succ := rfl
      simp only [cur, nxt, Kernel.run, expectation_bind, expectation_map,
        Kernel.before, Fin.cases_succ, Fin.cases_zero,
        show (⟨0,hn⟩ : Fin n) = 0 from rfl]
      cases n with
      | zero => omega
      | succ n =>
        simp only [Kernel.before, Fin.cases_zero, nextScore, Function.comp_def,
          Fin.cons_zero, expectation_const]
    | succ j =>
      have hj' : j+1 < n := by omega
      have cur : (⟨j+1,by omega⟩ : Fin (n+1)) = (⟨j,by omega⟩ : Fin n).succ := rfl
      have nxt : (⟨j+1+1,hj⟩ : Fin (n+1)) = (⟨j+1,hj'⟩ : Fin n).succ := rfl
      simp only [cur, nxt, Kernel.run, expectation_bind, expectation_map, Kernel.before, Fin.cases_succ]
      unfold expectation
      refine Finset.sum_congr rfl fun o _ => congrArg ((K.draw start (tape 0) o).toReal * ·) ?_
      exact ih (K.advance start (tape 0) o) (Fin.tail tape) j hj'

def slotScore (K : Kernel State Outcome padded) (start : State) (score : State → ℝ) (j : Fin T) : ℝ :=
  ∑ x : SourcePath Outcome T padded, K.pathWeight start x * score (K.before start x.1 x.2 j)

def preStopScore (K : Kernel State Outcome padded) (start : State) (score : State → ℝ) (T : ℕ) : ℝ :=
  (∑ t : Fin T, slotScore K start score t) / (T : ℝ)

/-- Testing the source state at the actual independent stop uses the same
    unconditioned weights as the virtual prefix average. -/
theorem preStopScore_eq_sampled (K : Kernel State Outcome padded) (start : State)
    (probe : State → PMF Bool) (T : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    preStopScore K start (fun s => (probe s true).toReal) T =
      (((K.withFreshStop start probe : PMF (Fin T × Bool)).map Prod.snd) true).toReal := by
  have perSlot (j : Fin T) :
      K.heavyMiss start (fun s (_ : Fin 1) => probe s) j =
        slotScore K start (fun s => (probe s true).toReal) j := by
    simpa only [Fintype.sum_unique, slotScore] using
      source_heavyMiss_weighted K start (fun s (_ : Fin 1) => probe s) j
  have sampled : ((K.withFreshStop start probe : PMF (Fin T × Bool)).map Prod.snd) =
      (PMF.uniformOfFintype (Fin T)).bind fun j =>
        (PMF.uniformOfFintype (Fin T → Fin padded)).bind fun tape =>
          (K.checkpoint start T tape j).bind probe := by
    have identity (p : PMF Bool) : p.map (fun b => b) = p := PMF.map_id p
    simp only [Kernel.withFreshStop, PMF.map_bind, PMF.map_comp, Function.comp_def, identity]
  conv_rhs => rw [sampled, ← expectation_success]
  rw [preStopScore]
  simp_rw [← perSlot, expectation_bind, expectation_success, expectation_uniform]
  simp only [Kernel.heavyMiss, Kernel.checkpointTest, Fintype.sum_unique, Fintype.card_fin]

private theorem slotScore_byTape (K : Kernel State Outcome padded) (start : State)
    (score : State → ℝ) (j : Fin T) : slotScore K start score j =
      (∑ tape : Fin T → Fin padded, expectation (K.run start T tape)
        (fun out => score (K.before start tape out j))) / Fintype.card (Fin T → Fin padded) := by
  simp only [slotScore, Fintype.sum_prod_type, Kernel.pathWeight, div_mul_eq_mul_div, expectation, Finset.sum_div]

theorem slotScore_succ (K : Kernel State Outcome padded) (start : State) (score : State → ℝ)
    (j : ℕ) (hj : j+1 < T) : slotScore K start score ⟨j+1,hj⟩ =
      ∑ x : SourcePath Outcome T padded, K.pathWeight start x *
        nextScore K score (K.before start x.1 x.2 ⟨j,by omega⟩) (x.1 ⟨j,by omega⟩) := by
  rw [slotScore_byTape]
  simp only [Fintype.sum_prod_type, Kernel.pathWeight, div_mul_eq_mul_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro tape _
  rw [← Finset.sum_div]
  exact congrArg (fun x : ℝ => x / Fintype.card (Fin T → Fin padded))
    (fixedTape_step K start score T tape j hj)

theorem preStop_loss (K : Kernel State Outcome padded) (start : State) (score : State → ℝ)
    (hT : 0 < T) (hPad : 0 < padded) {cycleCost : ℝ} (hcost : 0 ≤ cycleCost)
    (localBound : ∀ (j : ℕ) (hj : j+1 < T) (x : SourcePath Outcome T padded),
      0 < K.pathWeight start x →
       let s := K.before start x.1 x.2 ⟨j,by omega⟩
       score s - nextScore K score s (x.1 ⟨j,by omega⟩) ≤ cycleCost) :
    score start - preStopScore K start score T ≤ ((T-1 : ℕ) : ℝ) * cycleCost := by
  have step (j : ℕ) (hj : j+1 < T) :
      slotScore K start score (⟨j,by omega⟩ : Fin T) - slotScore K start score ⟨j+1,hj⟩ ≤ cycleCost := by
    conv_lhs => rw [slotScore_succ K start score j hj]
    unfold slotScore
    rw [← Finset.sum_sub_distrib, ← one_mul cycleCost, ← K.pathWeight_sum start hPad, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_sub]
    rcases (K.pathWeight_nonneg start x).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (localBound j hj x hp) hp.le
  have first (h0 : 0 < T) : slotScore K start score ⟨0,h0⟩ = score start := by
    cases T with
    | zero => omega
    | succ T =>
      unfold slotScore
      have hs (x : SourcePath Outcome (T+1) padded) : K.before start x.1 x.2 ⟨0,h0⟩ = start := rfl
      simp only [hs, ← Finset.sum_mul, K.pathWeight_sum start hPad, one_mul]
  have prefixBound (j : ℕ) (hj : j < T) : score start - slotScore K start score ⟨j,hj⟩ ≤ (j : ℝ) * cycleCost := by
    induction j with
    | zero => rw [first hj]; simp
    | succ j ih =>
      have hstep := step j hj
      have hprevious := ih (show j < T by omega)
      push_cast
      rw [add_mul, one_mul]
      linarith only [hstep, hprevious]
  let bound := ((T-1 : ℕ) : ℝ) * cycleCost
  have each (j : Fin T) : score start - slotScore K start score j ≤ bound :=
    (prefixBound j.val j.isLt).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show j.val ≤ T-1 by have := j.isLt; omega)) hcost)
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have mean : score start - bound ≤ preStopScore K start score T := by
    unfold preStopScore
    apply (le_div_iff₀ ht).mpr
    have sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun j _ => each j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
    rw [sub_mul, mul_comm (score start), mul_comm bound]
    linarith only [sum]
  exact sub_le_comm.mp mean

section RootCompletion

variable {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] [DecidableEq A] {d r : ℕ}

/-- Score after the root-completion instrument, with its real transcript deciding
    the continuation. The input here is the local block before global weighting. -/
def completionScore {C : Type} (P : C → RecorderInstrument.Plan Ω E A d)
    (R : Program P) (c : C) (ρ : JointOperator d r) : ℝ :=
  ∑ ω, success (R.guess c ω) ((P c).root.branch ω ρ)

theorem prefixScore_zero_eq (K : Kernel State Outcome padded) (start : State)
    (state : State → JointOperator d r) (hstate : ∀ s, (state s).PosSemidef)
    (P : (Fin T × SourcePath Outcome T padded) → RecorderInstrument.Plan Ω E A d) (R : Program P) :
    prefixScore (sourceCheckpoints K start state hstate) R 0 =
      (∑ j : Fin T, ∑ x : SourcePath Outcome T padded, K.pathWeight start x *
        completionScore P R (j,x) (state (K.before start x.1 x.2 j))) / (T : ℝ) := by
  unfold prefixScore atRoot
  have unit (c : Fin T × SourcePath Outcome T padded) (ω : Ω) (ρ : JointOperator d r) :
      (∑ h : RecorderInstrument.History E A 0, success (R.guess c ω) (((P c).runCycles ω 0).branch h ρ)) =
        success (R.guess c ω) ρ := by
    change (∑ _ : Unit, success (R.guess c ω) (((P c).runCycles ω 0).branch () ρ)) = _
    simp only [(P c).prefix_zero_branch, Fintype.sum_unique]
  simp only [unit]
  apply congrArg (fun a : ℝ => a / (T : ℝ))
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · apply Finset.sum_congr rfl
    intro x _
    simp only [sourceCheckpoints, Checkpoints.ofWeighted, ite_true,
      completionScore, success, branch_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul, Finset.mul_sum]
  · intro u _ hu
    simp [sourceCheckpoints, Checkpoints.ofWeighted, hu, success]
  · simp

/-- Bound the source contribution to `RecorderRepairCost.toStepsOnPrefixes`.
    The two endpoint inequalities hold on individual positive source paths. -/
theorem bound (K : Kernel State Outcome padded) (start : State)
    (score estimated : State → ℝ) (state : State → JointOperator d r) (hstate : ∀ s, (state s).PosSemidef)
    (P : (Fin T × SourcePath Outcome T padded) → RecorderInstrument.Plan Ω E A d) (R : Program P)
    (hT : 0 < T) (hPad : 0 < padded) {cycleCost estimateCost rootCost : ℝ} (hcost : 0 ≤ cycleCost)
    (localBound : ∀ (j : ℕ) (hj : j+1 < T) (x : SourcePath Outcome T padded),
      0 < K.pathWeight start x →
      let s := K.before start x.1 x.2 ⟨j,by omega⟩
      score s - nextScore K score s (x.1 ⟨j,by omega⟩) ≤ cycleCost)
    (estimate : ∀ (t : Fin T) (x : SourcePath Outcome T padded), 0 < K.pathWeight start x →
      let s := K.before start x.1 x.2 t
      score s - estimated s ≤ estimateCost)
    (complete : ∀ (t : Fin T) (x : SourcePath Outcome T padded), 0 < K.pathWeight start x →
      let s := K.before start x.1 x.2 t
      estimated s - completionScore P R (t,x) (state s) ≤ rootCost) :
    score start - prefixScore (sourceCheckpoints K start state hstate) R 0 ≤
      ((T-1 : ℕ) : ℝ) * cycleCost + estimateCost + rootCost := by
  have hPre := preStop_loss K start score hT hPad hcost localBound
  have after : preStopScore K start score T - prefixScore (sourceCheckpoints K start state hstate) R 0 ≤
      estimateCost + rootCost := by
    rw [prefixScore_zero_eq, preStopScore, ← sub_div, ← Finset.sum_sub_distrib]
    have ht : (0 : ℝ) < T := by exact_mod_cast hT
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ ∑ _t : Fin T, (estimateCost + rootCost) := by
        apply Finset.sum_le_sum
        intro t _
        rw [slotScore, ← Finset.sum_sub_distrib, ← one_mul (estimateCost + rootCost),
          ← K.pathWeight_sum start hPad, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro x _
        rw [← mul_sub]
        rcases (K.pathWeight_nonneg start x).eq_or_lt with hz | hp
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (by linarith only [estimate t x hp, complete t x hp]) hp.le
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  linarith only [hPre, after]

end RootCompletion

section StoppedEstimate

open SourceStopExecution.Recorder SourceStopExecution.Quantum ProverInstruments

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

/-- The actual terminal source estimate, followed by a score on the returned
    normalized state and estimate label. An abort scores zero. -/
def stoppedEstimateScore (s : Memory d) (score : Fin estimates → ProverInstruments.State d → ℝ) : ℝ :=
  if s.alive then expectation (law R.estimate s.state) fun a =>
    a.elim 0 fun e => score e (posterior R.estimate s.state (some e))
  else 0

theorem stoppedEstimateScore_eq (s : Memory d)
    (test : Option (Fin estimates × ProverInstruments.State d) → PMF Bool)
    (abort : test none true = 0) :
    stoppedEstimateScore R s (fun e ρ => (test (some (e,ρ)) true).toReal) =
      ((R.stopEstimate s).bind test true).toReal := by
  cases ha : s.alive
  · simp [stoppedEstimateScore, Operations.stopEstimate, ha, abort]
  · simp only [stoppedEstimateScore, Operations.stopEstimate, ha, ite_true, Bool.not_true,
      Bool.false_eq_true, ite_false, PMF.bind_map]
    conv_rhs => rw [← expectation_success, expectation_bind]
    simp only [expectation_success]
    unfold expectation
    apply Finset.sum_congr rfl
    intro a _
    cases a <;> simp [abort]

/-- The estimate retains the original first-positive record log for the
    continuation. Only the quantum state and estimate label are updated. -/
def loggedStoppedEstimateScore
    (score : Kernel.Log (padded := padded) (Outcome := SourceOutcome estimates seeds indices fingerprints) →
      Fin estimates → ProverInstruments.State d → ℝ)
    (p : SourceMemory padded d estimates seeds indices fingerprints) : ℝ :=
  stoppedEstimateScore R p.1 (score p.2)

/-- The measured stop keeps the full prior log and tests only the estimate
    returned at the independently sampled slot. -/
theorem loggedStoppedEstimate_eq_sampled [Nonempty (Fin seeds)] (s : Memory d) (T : ℕ)
    [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (test : Kernel.Log (padded := padded) (Outcome := SourceOutcome estimates seeds indices fingerprints) →
      Option (Fin estimates × ProverInstruments.State d) → PMF Bool)
    (abort : ∀ log, test log none true = 0) :
    preStopScore R.kernel.logged (s,[])
      (loggedStoppedEstimateScore R (fun log e ρ => (test log (some (e,ρ)) true).toReal)) T =
      (((R.kernel.logged.withFreshStop (s,[])
        (fun p => (R.stopEstimate p.1).bind (test p.2)) : PMF (Fin T × Bool)).map Prod.snd) true).toReal := by
  have h : loggedStoppedEstimateScore R (fun log e ρ => (test log (some (e,ρ)) true).toReal) =
      (fun p => (((R.stopEstimate p.1).bind (test p.2)) true).toReal) :=
    funext fun p => stoppedEstimateScore_eq R p.1 (test p.2) (abort p.2)
  rw [h]
  exact preStopScore_eq_sampled R.kernel.logged (s,[])
    (fun p => (R.stopEstimate p.1).bind (test p.2)) T

section ConcreteBound

variable [Nonempty (Fin seeds)]
variable {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] [DecidableEq A] {rootDim r : ℕ}

/-- Apply the local source CMSZ estimates at the visited logged checkpoints. -/
theorem bound_recorded (s : Memory d) (hT : 0 < T) (hPad : 0 < padded)
    (score : SourceMemory padded d estimates seeds indices fingerprints → ℝ)
    (post : Kernel.Log (padded := padded) (Outcome := SourceOutcome estimates seeds indices fingerprints) →
      Fin estimates → ProverInstruments.State d → ℝ)
    (state : SourceMemory padded d estimates seeds indices fingerprints → JointOperator rootDim r)
    (hstate : ∀ p, (state p).PosSemidef)
    (P : SourceLabel T padded estimates seeds indices fingerprints → RecorderInstrument.Plan Ω E A rootDim)
    (G : Program P) {cycleCost estimateCost rootCost : ℝ} (hcost : 0 ≤ cycleCost)
    (localBound : ∀ (j : ℕ) (hj : j+1 < T)
        (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded),
      0 < R.kernel.logged.pathWeight (s,[]) x →
      let p := R.kernel.logged.before (s,[]) x.1 x.2 ⟨j,by omega⟩
      score p - nextScore R.kernel.logged score p (x.1 ⟨j,by omega⟩) ≤ cycleCost)
    (estimate : ∀ (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded),
      0 < R.kernel.logged.pathWeight (s,[]) x →
      let p := R.kernel.logged.before (s,[]) x.1 x.2 t
      score p - loggedStoppedEstimateScore R post p ≤ estimateCost)
    (complete : ∀ (t : Fin T) (x : SourcePath (SourceOutcome estimates seeds indices fingerprints) T padded),
      0 < R.kernel.logged.pathWeight (s,[]) x →
      let p := R.kernel.logged.before (s,[]) x.1 x.2 t
      loggedStoppedEstimateScore R post p - completionScore P G (t,x) (state p) ≤ rootCost) :
    score (s,[]) - prefixScore (sourceCheckpoints R.kernel.logged (s,[]) state hstate) G 0 ≤
      ((T-1 : ℕ) : ℝ) * cycleCost + estimateCost + rootCost :=
  bound R.kernel.logged (s,[]) score (loggedStoppedEstimateScore R post) state hstate P G
    hT hPad hcost localBound estimate complete

end ConcreteBound

end StoppedEstimate

end
end OwfCommit.SourceRepairCost
