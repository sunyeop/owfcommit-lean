import OwfCommit.Simulation.MatchedSimulation

/-!
# Sequential matrix commitments

At each entry the receiver runs actual instruments for `BitProtocol`. The
terminal label determines the next public history and the normalized
receiver/reference state. Retained sender tapes may be fixed in a public
analysis branch; a switched entry always uses a fresh, unretained tape.
-/

namespace OwfCommit.MatrixSessionHybrid

open ClassicalInteraction MatchedSimulation
open scoped ENNReal ComplexOrder

noncomputable section

structure Density (d r : ℕ) where
  matrix : JointOperator d r
  positive : matrix.PosSemidef
  normalized : matrix.trace = 1

structure Step (d : ℕ) where
  messages : Finset Message
  instrument : Transcript → Message → Instrument (Option (↥messages)) d

def Step.receiver {d r : ℕ} (S : Step d) (ρ : Density d r) : QuantumReceiver where
  privateDim := d
  referenceDim := r
  messages := S.messages
  initial := ρ.matrix
  initial_pos := ρ.positive
  initial_trace := ρ.normalized
  step := S.instrument

def PublicTrace.aborted {Reply : Type} : {k : ℕ} → PublicTrace Reply k → Bool
  | 0, _ => false
  | _ + 1, (_, none) => true
  | _ + 1, (_, some (_, rest)) => PublicTrace.aborted rest

/-- A fixed tape stays in the analysis context for a retained entry. Without
a fixed tape, the session averages over the honest independent sender tape. -/
def terminalBlock (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) (b : Bool)
    (tape : Option (Bits (P.senderCoins n))) (u : Label P n R) :
    JointOperator R.privateDim R.referenceDim :=
  match tape with
  | none => block P R n b u
  | some s => tapeBlock P R n b s u

def terminalMass (P : BitProtocol) (n : ℕ) (R : QuantumReceiver) (b : Bool)
    (tape : Option (Bits (P.senderCoins n))) (u : Label P n R) : ℝ :=
  (terminalBlock P n R b tape u).trace.re

@[simp] theorem terminalMass_fresh (P : BitProtocol) (n : ℕ) (R : QuantumReceiver)
    (b : Bool) (u : Label P n R) : terminalMass P n R b none u = probability P R n b u := rfl

theorem terminalBlock_eq_mass_smul (P : BitProtocol) (n : ℕ) (R : QuantumReceiver)
    (b : Bool) (tape : Option (Bits (P.senderCoins n))) (u : Label P n R) :
    terminalBlock P n R b tape u = terminalMass P n R b tape u • conditional P R n u := by
  classical
  cases tape with
  | none => exact block_eq_probability_smul P R n b u
  | some s =>
    simp only [terminalMass, terminalBlock, tapeBlock_eq]
    by_cases hu : followsSender P R n b s (P.rounds n) [] u.val
    · simp only [hu, ite_true]
      let A := R.runBranch (P.rounds n) [] u.val R.initial
      change A = A.trace.re • (if A.trace.re = 0 then R.initial else A.trace.re⁻¹ • A)
      by_cases ht : A.trace.re = 0
      · have hpos : A.PosSemidef := R.runBranch_pos _ _ _ R.initial_pos
        have hz : A.trace = 0 := by
          apply Complex.ext
          · simpa only [Complex.zero_re] using ht
          · simpa only [Complex.zero_im] using (Complex.nonneg_iff.mp hpos.trace_nonneg).2.symm
        rw [ht, ite_eq_left rfl, zero_smul, hpos.trace_eq_zero_iff.mp hz]
      · rw [ite_eq_right ht, ← mul_smul, mul_inv_cancel₀ ht, one_smul]
    · simp [hu]

theorem terminalMass_nonneg (P : BitProtocol) (n : ℕ) (R : QuantumReceiver)
    (b : Bool) (tape : Option (Bits (P.senderCoins n))) (u : Label P n R) :
    0 ≤ terminalMass P n R b tape u := by
  cases tape with
  | none => exact probability_nonneg P R n b u
  | some s =>
    classical
    simp only [terminalMass, terminalBlock, tapeBlock_eq]
    split
    · exact (Complex.nonneg_iff.mp (R.runBranch_pos _ _ _ R.initial_pos).trace_nonneg).1
    · simp

theorem terminalMass_total (P : BitProtocol) (n : ℕ) (R : QuantumReceiver)
    (b : Bool) (tape : Option (Bits (P.senderCoins n))) :
    ∑ u : Label P n R, terminalMass P n R b tape u = 1 := by
  cases tape with
  | none => exact sum_probability P R n b
  | some s =>
    change ∑ u : Label P n R, (tapeBlock P R n b s u).trace.re = 1
    exact (map_sum Complex.reAddGroupHom _ _).symm.trans
      (congrArg Complex.re (sum_tapeBlock_trace P R n b s))

/-- The history is private analysis context plus observed classical data.
The adaptive instrument and history update depend only on that history,
the public session index, and messages. The final test may use the entire
terminal history and joint receiver/reference state, including on abort. -/
structure Plan (P : BitProtocol) (n m d r : ℕ) (History : Type) where
  step : Fin m → History → Step d
  advance : (i : Fin m) → (h : History) →
    PublicTrace (↥(step i h).messages) (P.rounds n) → History
  retained : Fin m → Option (Bits (P.senderCoins n))
  test : History → Density d r → ℝ
  test_range : ∀ h ρ, test h ρ ∈ Set.Icc (0 : ℝ) 1

private theorem weightedDiff_dominated {α : Type*} [Fintype α]
    (w a b : α → ℝ) (hw : ∀ u, 0 ≤ w u) (hsum : ∑ u, w u = 1) :
    ∃ u, |(∑ x, w x * b x) - ∑ x, w x * a x| ≤ |b u - a u| := by
  classical
  have hnonempty : (Finset.univ : Finset α).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun x => |b x - a x|) hnonempty
  refine ⟨u, ?_⟩
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, |w x * b x - w x * a x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, w x * |b u - a u| := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left (hu x hx) (hw x)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

def hybrid {m : ℕ} (a b : Fin m → Bool) (j : ℕ) (i : Fin m) : Bool :=
  if i.val < j then b i else a i

@[simp] theorem hybrid_zero {m : ℕ} (a b : Fin m → Bool) : hybrid a b 0 = a := by
  funext i
  simp [hybrid]

@[simp] theorem hybrid_last {m : ℕ} (a b : Fin m → Bool) : hybrid a b m = b := by
  funext i
  simp [hybrid, i.isLt]

namespace Plan

variable {P : BitProtocol} {n m d r : ℕ} {History : Type} (D : Plan P n m d r History)

abbrev receiver (i : Fin m) (h : History) (ρ : Density d r) : QuantumReceiver :=
  (D.step i h).receiver ρ

def afterState (i : Fin m) (h : History) (ρ : Density d r)
    (u : Label P n (D.receiver i h ρ)) : Density d r where
  matrix := conditional P (D.receiver i h ρ) n u
  positive := conditional_pos P (D.receiver i h ρ) n u
  normalized := conditional_trace P (D.receiver i h ρ) n u

def run (bits : Fin m → Bool) : List (Fin m) → History → Density d r → ℝ
  | [], h, ρ => D.test h ρ
  | i :: rest, h, ρ =>
    ∑ u : Label P n (D.receiver i h ρ),
      terminalMass P n (D.receiver i h ρ) (bits i) (D.retained i) u *
        (if PublicTrace.aborted u.val then D.test (D.advance i h u.val) (D.afterState i h ρ u)
          else run bits rest (D.advance i h u.val) (D.afterState i h ρ u))

def after (bits : Fin m → Bool) (rest : List (Fin m)) (i : Fin m) (h : History) (ρ : Density d r)
    (u : Label P n (D.receiver i h ρ)) : ℝ :=
  if PublicTrace.aborted u.val then D.test (D.advance i h u.val) (D.afterState i h ρ u)
  else D.run bits rest (D.advance i h u.val) (D.afterState i h ρ u)

theorem run_cons (bits : Fin m → Bool) (i : Fin m) (rest : List (Fin m))
    (h : History) (ρ : Density d r) : D.run bits (i :: rest) h ρ =
      ∑ u : Label P n (D.receiver i h ρ),
        terminalMass P n (D.receiver i h ρ) (bits i) (D.retained i) u * D.after bits rest i h ρ u :=
  rfl

theorem run_range (bits : Fin m → Bool) (ls : List (Fin m)) (h : History) (ρ : Density d r) :
    D.run bits ls h ρ ∈ Set.Icc (0 : ℝ) 1 := by
  induction ls generalizing h ρ with
  | nil => exact D.test_range _ _
  | cons i rest ih =>
    rw [run_cons]
    have ha (u : Label P n (D.receiver i h ρ)) : D.after bits rest i h ρ u ∈ Set.Icc (0 : ℝ) 1 := by
      unfold after
      split
      · exact D.test_range _ _
      · exact ih _ _
    constructor
    · exact Finset.sum_nonneg fun u _ => mul_nonneg (terminalMass_nonneg ..) (ha u).1
    · calc
        _ ≤ ∑ u : Label P n (D.receiver i h ρ),
            terminalMass P n (D.receiver i h ρ) (bits i) (D.retained i) u :=
          Finset.sum_le_sum fun u _ => mul_le_of_le_one_right (terminalMass_nonneg ..) (ha u).2
        _ = _ := terminalMass_total ..

theorem after_range (bits : Fin m → Bool) (rest : List (Fin m)) (i : Fin m) (h : History)
    (ρ : Density d r) (u : Label P n (D.receiver i h ρ)) :
    D.after bits rest i h ρ u ∈ Set.Icc (0 : ℝ) 1 := by
  unfold after
  split
  · exact D.test_range _ _
  · exact D.run_range _ _ _ _

theorem run_congr {a b : Fin m → Bool} (ls : List (Fin m))
    (same : ∀ i ∈ ls, a i = b i) (h : History) (ρ : Density d r) :
    D.run a ls h ρ = D.run b ls h ρ := by
  induction ls generalizing h ρ with
  | nil => rfl
  | cons i rest ih =>
    rw [run_cons, run_cons, same i (by simp)]
    apply Finset.sum_congr rfl
    intro u _
    congr 1
    unfold after
    split
    · rfl
    · apply ih _ _ _
      exact fun j hj => same j (List.mem_cons_of_mem _ hj)

private theorem after_congr {a b : Fin m → Bool} (rest : List (Fin m))
    (same : ∀ i ∈ rest, a i = b i) (i : Fin m) (h : History) (ρ : Density d r)
    (u : Label P n (D.receiver i h ρ)) : D.after a rest i h ρ u = D.after b rest i h ρ u := by
  unfold after
  split
  · rfl
  · exact D.run_congr rest same _ _

private def zeroContinuation (i : Fin m) (h : History) (ρ : Density d r) : Continuation P n where
  receiver := D.receiver i h ρ
  score _ := 0
  range _ := ⟨le_rfl, zero_le_one⟩

/-- One actual continuation dominates the switch even when the preceding
sessions generate many possible histories. This is an analytic choice of
maximal absolute bias, with the true prefix weights retained in `run`. -/
theorem switch_fresh {a b : Fin m → Bool} (target : Fin m)
    (same : ∀ i, i ≠ target → a i = b i)
    (different : a target ≠ b target) (fresh : D.retained target = none)
    (ls : List (Fin m)) (distinct : ls.Nodup) (h : History) (ρ : Density d r) :
    ∃ C : Continuation P n,
      |D.run b ls h ρ - D.run a ls h ρ| ≤ |C.mean false - C.mean true| := by
  induction ls generalizing h ρ with
  | nil =>
    refine ⟨D.zeroContinuation target h ρ, ?_⟩
    rw [run, run, sub_self, abs_zero]
    exact abs_nonneg _
  | cons i rest ih =>
    obtain ⟨hnmem, hd⟩ := List.nodup_cons.mp distinct
    by_cases hi : i = target
    · subst i
      let C : Continuation P n := {
        receiver := D.receiver target h ρ
        score := D.after b rest target h ρ
        range := D.after_range b rest target h ρ }
      have hsame : ∀ i ∈ rest, a i = b i := fun i hi => same i (ne_of_mem_of_not_mem hi hnmem)
      have ha : D.run a (target :: rest) h ρ = C.mean (a target) := by
        rw [run_cons, Continuation.mean]
        simp only [fresh, terminalMass_fresh, C]
        exact Finset.sum_congr rfl fun u _ => congrArg (_ * ·) (D.after_congr rest hsame _ _ _ u)
      have hb : D.run b (target :: rest) h ρ = C.mean (b target) := by
        rw [run_cons, Continuation.mean]
        simp only [fresh, terminalMass_fresh, C]
      refine ⟨C, ?_⟩
      rw [ha, hb]
      cases hA : a target <;> cases hB : b target
      · exact (different (hA.trans hB.symm)).elim
      · rw [abs_sub_comm]
      · exact le_rfl
      · exact (different (hA.trans hB.symm)).elim
    · let w := terminalMass P n (D.receiver i h ρ) (b i) (D.retained i)
      obtain ⟨u, hu⟩ := weightedDiff_dominated w (D.after a rest i h ρ) (D.after b rest i h ρ)
        (fun u => terminalMass_nonneg ..) (terminalMass_total ..)
      have hlocal : ∃ C : Continuation P n,
          |D.after b rest i h ρ u - D.after a rest i h ρ u| ≤ |C.mean false - C.mean true| := by
        unfold after
        by_cases hstop : PublicTrace.aborted u.val = true
        · refine ⟨D.zeroContinuation target h ρ, ?_⟩
          simp only [hstop, ite_true, sub_self, abs_zero]
          exact abs_nonneg _
        · simp only [hstop]
          exact ih hd _ _
      obtain ⟨C, hC⟩ := hlocal
      exact ⟨C, (by rw [run_cons, run_cons, same i hi]; exact hu.trans hC)⟩

theorem select_switch (a b : Fin m → Bool) (j : ℕ) (hj : j < m)
    (agree : ∀ i s, D.retained i = some s → a i = b i)
    (h : History) (ρ : Density d r) : ∃ C : Continuation P n,
      |D.run (hybrid a b (j + 1)) (List.finRange m) h ρ -
        D.run (hybrid a b j) (List.finRange m) h ρ| ≤ |C.mean false - C.mean true| := by
  let i : Fin m := ⟨j, hj⟩
  have hsame (t : Fin m) (ht : t ≠ i) : hybrid a b j t = hybrid a b (j + 1) t := by
    have hne : t.val ≠ j := fun he => ht (Fin.ext he)
    have hc : t.val < j + 1 ↔ t.val < j := by omega
    simp only [hybrid, hc]
  by_cases hab : a i = b i
  · have he : hybrid a b j = hybrid a b (j + 1) := by
      funext t
      by_cases ht : t = i
      · subst t
        simp [hybrid, i, hab]
      · exact hsame t ht
    refine ⟨D.zeroContinuation i h ρ, ?_⟩
    rw [he, sub_self, abs_zero]
    exact abs_nonneg _
  · have hfresh : D.retained i = none := by
      cases ht : D.retained i with
      | none => rfl
      | some s => exact (hab (agree i s ht)).elim
    have hdiff : hybrid a b j i ≠ hybrid a b (j + 1) i := by
      simpa [hybrid, i] using hab
    exact D.switch_fresh i hsame hdiff hfresh (List.finRange m) (List.nodup_finRange m) h ρ

/-- Switch the committed bits one session at a time. Agreement on retained tapes ensures
that each switch concerns only an unretained position. -/
def matrixHybrids (a b : Fin m → Bool) (h : History) (ρ : Density d r)
    (agree : ∀ i s, D.retained i = some s → a i = b i) :
    MatrixHybrids P n m (D.run a (List.finRange m) h ρ) (D.run b (List.finRange m) h ρ) where
  value j := D.run (hybrid a b j) (List.finRange m) h ρ
  first := by rw [hybrid_zero]
  last := by rw [hybrid_last]
  switch j hj := D.select_switch a b j hj agree h ρ

end Plan

/-- One branch of the initial independent classical choices. The same
history and state are used at every hybrid within this branch. -/
structure Experiment (P : BitProtocol) (n m : ℕ) where
  privateDim : ℕ
  referenceDim : ℕ
  History : Type
  plan : Plan P n m privateDim referenceDim History
  real : Fin m → Bool
  simulated : Fin m → Bool
  agree : ∀ i s, plan.retained i = some s → real i = simulated i
  history : History
  initial : Density privateDim referenceDim

namespace Experiment

variable {P n m} (E : Experiment P n m)

def value (j : ℕ) : ℝ := E.plan.run (hybrid E.real E.simulated j) (List.finRange m) E.history E.initial

theorem value_range (j : ℕ) : E.value j ∈ Set.Icc (0 : ℝ) 1 := E.plan.run_range _ _ _ _

def matrixHybrids : MatrixHybrids P n m (E.value 0) (E.value m) where
  value := E.value
  first := rfl
  last := rfl
  switch j hj := E.plan.select_switch E.real E.simulated j hj E.agree E.history E.initial

end Experiment

/-- A common distribution of initial branches such as the permutation and
the retained tapes. Branch-specific adaptive strategies and correlated
initial receiver/reference states are allowed. -/
structure Ensemble (P : BitProtocol) (n m : ℕ) (Ω : Type) [Fintype Ω] where
  experiment : Ω → Experiment P n m
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace Ensemble

variable {P n m Ω} [Fintype Ω] (E : Ensemble P n m Ω)

def value (j : ℕ) : ℝ := ∑ x, E.weight x * (E.experiment x).value j

theorem value_range (j : ℕ) : E.value j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (E.nonneg x) ((E.experiment x).value_range j).1
  · change (∑ x, E.weight x * (E.experiment x).value j) ≤ 1
    rw [← E.total]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (E.nonneg x)
      ((E.experiment x).value_range j).2

def matrixHybrids : MatrixHybrids P n m (E.value 0) (E.value m) where
  value := E.value
  first := rfl
  last := rfl
  switch j hj := by
    obtain ⟨x, hx⟩ := weightedDiff_dominated E.weight (fun x => (E.experiment x).value j)
      (fun x => (E.experiment x).value (j + 1)) E.nonneg E.total
    obtain ⟨C, hC⟩ := (E.experiment x).matrixHybrids.switch j hj
    exact ⟨C, hx.trans hC⟩

theorem bias_le {ε : ℝ≥0∞} (hide : ∀ R, (ClassicalInteraction.views P n R).traceDistance ≤ ε) :
    ENNReal.ofReal |E.value m - E.value 0| ≤ (m : ℝ≥0∞) * ε := E.matrixHybrids.bias_le hide

end Ensemble

end

end OwfCommit.MatrixSessionHybrid
