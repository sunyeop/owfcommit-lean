import V19HeavySourceRepairLaw
import V19NativeGuessRepair
import V19RetainedWorkspace
import V19HeavyWitnessInstrument

/-! The scored prefix of CMSZ ValEst is an alternating projective
instrument. Its mean is unchanged by the subsequent bounded cleanup. -/
namespace OwfCommit.V19HeavySourceEstimate

open Matrix ClassicalInteraction ProverInstruments InstrumentComposition SourceRootReadout
open CompilerTarget SourceStopExecution
open scoped Classical ENNReal Kronecker ComplexOrder
noncomputable section

open private OwfCommit.RecorderInstrument.follow OwfCommit.RecorderInstrument.follow_at
  OwfCommit.RecorderInstrument.keepLabel OwfCommit.RecorderInstrument.keepLabel_at
  OwfCommit.RecorderInstrument.trace_unit from RecorderInstrument
open private OwfCommit.V19RetainedWorkspace.unitReference_inj
  OwfCommit.V19RetainedWorkspace.unitTrace from V19RetainedWorkspace

namespace Alternating

variable {F : Type} [Fintype F] [DecidableEq F]

def equalEffect (A B : Matrix F F ℂ) : Matrix F F ℂ :=
  1 - A - B + A * B + B * A

private theorem equalEffect_comm (A B : Matrix F F ℂ) :
    equalEffect A B = equalEffect B A := by
  unfold equalEffect
  noncomm_ring

def outcome (P : Matrix F F ℂ) (b : Bool) : Matrix F F ℂ :=
  if b then P else 1-P

private theorem outcome_square (P : Matrix F F ℂ) (hP : P*P=P) (b : Bool) :
    outcome P b * outcome P b = outcome P b := by
  cases b
  · simp [outcome, mul_sub, sub_mul, hP]
  · exact hP

private theorem outcome_orthogonal (P : Matrix F F ℂ) (hP : P*P=P) (b c : Bool) (h : b ≠ c) :
    outcome P b * outcome P c = 0 := by
  cases b <;> cases c <;> simp_all [outcome, mul_sub, sub_mul]

private theorem equalEffect_partition (A B : Matrix F F ℂ) (hA : A*A=A) :
    (∑ b, outcome A b * outcome B b * outcome A b) = equalEffect A B := by
  rw [Fintype.sum_bool]
  simp only [outcome,Bool.false_eq_true,ite_false,ite_true,equalEffect]
  simp only [mul_sub, sub_mul, one_mul, mul_one, hA]
  noncomm_ring

private theorem sandwich_equal (A B : Matrix F F ℂ) (hA : A*A=A) (b : Bool) :
    outcome A b * equalEffect A B * outcome A b = outcome A b * outcome B b * outcome A b := by
  rw [← equalEffect_partition A B hA, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single b]
  · rw [← mul_assoc (outcome A b) _ (outcome A b), ← mul_assoc (outcome A b) _ (outcome B b),
      outcome_square A hA, mul_assoc (outcome A b * outcome B b), outcome_square A hA]
  · intro j _ h
    rw [← mul_assoc (outcome A b) _ (outcome A j), ← mul_assoc (outcome A b) _ (outcome B j),
      outcome_orthogonal A hA b j h.symm, zero_mul,zero_mul,zero_mul]
  · simp

def transition (P : Matrix F F ℂ) (b : Bool) (ρ : Matrix F F ℂ) : Matrix F F ℂ :=
  outcome P b * ρ * outcome P b

theorem transition_again (P : Matrix F F ℂ) (hP : P*P=P) (b : Bool) (ρ : Matrix F F ℂ) :
    transition P b (transition P b ρ) = transition P b ρ := by
  let K := outcome P b
  have sq : K*K=K := outcome_square P hP b
  change K * (K*ρ*K) * K = K*ρ*K
  calc
    _ = K*K*ρ*(K*K) := by simp only [mul_assoc]
    _ = _ := by rw [sq]

private theorem trace_push (A P ρ : Matrix F F ℂ) (b : Bool) :
    (A * transition P b ρ).trace = (outcome P b * A * outcome P b * ρ).trace := by
  simpa only [transition,mul_assoc] using
    Matrix.trace_mul_cycle (A * outcome P b) ρ (outcome P b)

private theorem transition_equal_trace (A B ρ : Matrix F F ℂ) (hA : A*A=A) (hB : B*B=B)
    (b : Bool) (hρ : transition B b ρ = ρ) :
    (transition A b ρ).trace = (equalEffect A B * ρ).trace := by
  calc
    _ = (outcome A b * ρ).trace := by
      unfold transition
      rw [Matrix.trace_mul_cycle, outcome_square A hA]
    _ = (outcome A b * transition B b ρ).trace := by rw [hρ]
    _ = (outcome B b * outcome A b * outcome B b * ρ).trace := trace_push .. 
    _ = (outcome B b * equalEffect B A * outcome B b * ρ).trace := by rw [sandwich_equal B A hB]
    _ = (equalEffect A B * ρ).trace := by rw [← trace_push, hρ, equalEffect_comm B A]

private theorem transition_preserves_equal (A B ρ : Matrix F F ℂ) (hA : A*A=A) :
    (∑ b, (equalEffect A B * transition A b ρ).trace) = (equalEffect A B * ρ).trace := by
  simp_rw [trace_push,sandwich_equal A B hA]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, equalEffect_partition A B hA]

/-- The weighted count of successive equal results. The projectors are
swapped at the recursive call, and its state is the full unnormalized
Lüders branch. -/
def tally (A B : Matrix F F ℂ) : ℕ → Bool → Matrix F F ℂ → ℂ
  | 0, _, _ => 0
  | n+1, b, ρ =>
    (transition A b ρ).trace + ∑ c : Bool, tally B A n c (transition A c ρ)

theorem tally_eq (A B ρ : Matrix F F ℂ) (hA : A*A=A) (hB : B*B=B)
    (n : ℕ) (b : Bool) (hρ : transition B b ρ = ρ) :
    tally A B n b ρ = n * (equalEffect A B * ρ).trace := by
  induction n generalizing A B ρ b with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,transition_equal_trace A B ρ hA hB b hρ]
    simp_rw [ih B A _ hB hA _ (transition_again A hA _ ρ)]
    rw [equalEffect_comm B A,← Finset.mul_sum,transition_preserves_equal A B ρ hA]
    push_cast
    ring

theorem tally_initialized {K : Type} [Fintype K] [DecidableEq K]
    (A B : Matrix F F ℂ) (J : Matrix F K ℂ) (ρ : Matrix K K ℂ)
    (hA : A*A=A) (hB : B*B=B) (support : B * J = J) (selfB : Bᴴ=B) (n : ℕ) :
    tally A B n true (J*ρ*Jᴴ) = n * ((Jᴴ*A*J)*ρ).trace := by
  have adj : Jᴴ * B = Jᴴ := by
    simpa only [Matrix.conjTranspose_mul,selfB] using congrArg Matrix.conjTranspose support
  have supp : transition B true (J*ρ*Jᴴ) = J*ρ*Jᴴ := by
    change B * (J*ρ*Jᴴ) * B = _
    calc
      _ = (B*J)*ρ*(Jᴴ*B) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [support,adj]
  rw [tally_eq A B _ hA hB n true supp]
  congr 1
  rw [← transition_equal_trace A B _ hA hB true supp]
  simp only [transition, outcome, ite_true]
  rw [Matrix.trace_mul_cycle, hA]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle A (J*ρ) Jᴴ

/-- The actual operator on each measured history, before any normalization. -/
def history (A B : Matrix F F ℂ) : (n : ℕ) → (Fin n → Bool) → Matrix F F ℂ → Matrix F F ℂ
  | 0, _, ρ => ρ
  | n+1, h, ρ => history B A n (Fin.tail h) (transition A (h 0) ρ)

def countMatches : (n : ℕ) → Bool → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | n+1, b, h => (if b = h 0 then 1 else 0) + countMatches n (h 0) (Fin.tail h)

private theorem transition_trace_sum (A ρ : Matrix F F ℂ) (hA : A*A=A) :
    (∑ b, (transition A b ρ).trace) = ρ.trace := by
  have traceOutcome (b : Bool) :
      (transition A b ρ).trace = (outcome A b * ρ).trace := by
    unfold transition
    rw [Matrix.trace_mul_cycle,outcome_square _ hA]
  simp_rw [traceOutcome]
  rw [Fintype.sum_bool,← Matrix.trace_add,← Matrix.add_mul]
  simp [outcome]

theorem history_trace_sum (A B ρ : Matrix F F ℂ) (hA : A*A=A) (hB : B*B=B) (n : ℕ) :
    (∑ h : Fin n → Bool, (history A B n h ρ).trace) = ρ.trace := by
  induction n generalizing A B ρ with
  | zero => simp [history]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    change (∑ b : Bool, ∑ h : Fin n → Bool, (history A B (n+1) (Fin.cons b h) ρ).trace) = _
    simp only [history,Fin.cons_zero,Fin.tail_cons,ih B A _ hB hA]
    exact transition_trace_sum A ρ hA

/-- The direct path-weighted mean counts every continuing branch at its
original weight. -/
theorem tally_eq_history (A B ρ : Matrix F F ℂ) (hA : A*A=A) (hB : B*B=B) (n : ℕ) (b : Bool) :
    (∑ h : Fin n → Bool, (countMatches n b h : ℂ) * (history A B n h ρ).trace) = tally A B n b ρ := by
  induction n generalizing A B ρ b with
  | zero => simp [countMatches,tally]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type]
    change (∑ c : Bool, ∑ h : Fin n → Bool, (countMatches (n+1) b (Fin.cons c h) : ℂ) *
      (history A B (n+1) (Fin.cons c h) ρ).trace) = _
    simp only [countMatches,history,Fin.cons_zero,Fin.tail_cons, Nat.cast_add,
      add_mul,Finset.sum_add_distrib,← Finset.mul_sum,history_trace_sum B A _ hB hA,
      ih B A _ hB hA,tally]
    congr 1
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [hc.symm]
    · simp

theorem mean_initialized {K : Type} [Fintype K] [DecidableEq K]
    (A B : Matrix F F ℂ) (J : Matrix F K ℂ) (ρ : Matrix K K ℂ)
    (hA : A*A=A) (hB : B*B=B) (support : B * J = J) (selfB : Bᴴ=B) {n : ℕ} (hn : 0<n)
    (iso : Jᴴ*J=1) :
    (∑ h : Fin n → Bool, (2 * (countMatches n true h : ℂ) / n - 1/2) *
      (history A B n h (J*ρ*Jᴴ)).trace) = 2 * ((Jᴴ*A*J)*ρ).trace - ρ.trace/2 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp only [sub_mul,div_mul_eq_mul_div,mul_assoc,one_mul,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.mul_sum,history_trace_sum A B _ hA hB]
  rw [tally_eq_history A B _ hA hB n true,tally_initialized A B J ρ hA hB support selfB n]
  have trInit : (J*ρ*Jᴴ).trace = ρ.trace := by
    rw [Matrix.trace_mul_cycle,iso,Matrix.one_mul]
  rw [trInit]
  field_simp

end Alternating

structure Projection (d : ℕ) where
  op : Operator d
  adjoint : opᴴ = op
  idem : op * op = op

namespace Projection

variable {d : ℕ} (P : Projection d)

def outcome (b : Bool) : Operator d := if b then P.op else 1-P.op

theorem outcome_adjoint (b : Bool) : (P.outcome b)ᴴ = P.outcome b := by
  cases b <;> simp [outcome,Matrix.conjTranspose_sub,P.adjoint]

theorem outcome_idem (b : Bool) : P.outcome b * P.outcome b = P.outcome b := by
  cases b with
  | true => exact P.idem
  | false =>
    change (1-P.op) * (1-P.op) = 1-P.op
    simp [Matrix.sub_mul, Matrix.mul_sub, P.idem]

/-- The two physical Lüders branches, with their original projectors. -/
def instrument : Instrument Bool d where
  rank _ := 1
  kraus b _ := P.outcome b
  complete := by
    simp only [Fintype.sum_unique, outcome_adjoint, outcome_idem, Fintype.sum_bool]
    simp [outcome]

def branch (b : Bool) (ρ : Operator d) : Operator d :=
  P.outcome b * ρ * P.outcome b

theorem instrument_branch (b : Bool) (ρ : Operator d) :
    branchOperator P.instrument b ρ = P.branch b ρ := by
  change (∑ _ : Fin 1, P.outcome b * ρ * (P.outcome b)ᴴ) = _
  rw [Fintype.sum_unique,outcome_adjoint]
  rfl

end Projection

variable {d : ℕ}

/-- Retain all the measured bits of the alternating prefix. -/
def alternation : (n : ℕ) → Projection d → Projection d → Instrument (Fin n → Bool) d
  | 0, _, _ => sample (PMF.pure fun k => k.elim0) d
  | n+1, P, Q => OwfCommit.RecorderInstrument.follow P.instrument
      (fun _ => alternation n Q P) (fun b h => Fin.cons b h)

theorem alternation_branch (n : ℕ) (P Q : Projection d) (b : Bool) (h : Fin n → Bool)
    (ρ : Operator d) :
    branchOperator (alternation (n+1) P Q) (Fin.cons b h) ρ =
      branchOperator (alternation n Q P) h (P.branch b ρ) := by
  let combine : Bool → (Fin n → Bool) → Fin (n+1) → Bool := fun b h => Fin.cons b h
  have head (b : Bool) (h : Fin n → Bool) : combine b h 0 = b := Fin.cons_zero _ _
  have inj (b : Bool) : Function.Injective (combine b) := by
    intro h h' eq
    funext j
    simpa only [combine,Fin.cons_succ] using congrFun eq j.succ
  have fixed := OwfCommit.RecorderInstrument.follow_at
    P.instrument (fun _ => alternation n Q P) combine (fun x => x 0) head inj
    b h (unitReference ρ)
  simp only [unitReference_branch,Projection.instrument_branch] at fixed
  exact OwfCommit.V19RetainedWorkspace.unitReference_inj fixed

theorem alternation_history (n : ℕ) (P Q : Projection d) (h : Fin n → Bool) (ρ : Operator d) :
    branchOperator (alternation n P Q) h ρ = Alternating.history P.op Q.op n h ρ := by
  induction n generalizing P Q ρ with
  | zero =>
    have eq : h = (fun k : Fin 0 => k.elim0) := Subsingleton.elim _ _
    subst h
    apply OwfCommit.V19RetainedWorkspace.unitReference_inj
    rw [← unitReference_branch,alternation,sample_branch]
    simp [Alternating.history]
  | succ n ih =>
    conv_lhs => rw [← Fin.cons_self_tail h,alternation_branch]
    exact ih Q P (Fin.tail h) (P.branch (h 0) ρ)

/-- Count equal consecutive outcomes, treating the initialized B=1
as the bit immediately preceding the first scored measurement. -/
abbrev repetitions := Alternating.countMatches

theorem repetitions_le (n : ℕ) (prev : Bool) (h : Fin n → Bool) :
    repetitions n prev h ≤ n := by
  induction n generalizing prev with
  | zero => rfl
  | succ n ih =>
    change Alternating.countMatches (n+1) prev h ≤ n+1
    rw [Alternating.countMatches]
    have tail := ih (h 0) (Fin.tail h)
    change Alternating.countMatches n (h 0) (Fin.tail h) ≤ n at tail
    split <;> omega

/-- At most the specified number of additional A/B pairs. B's success
stops cleanup, and the cutoff returns the state with its earlier score. -/
def cleanup (P Q : Projection d) : ℕ → Bool → Instrument Unit d
  | 0, _ => sample (PMF.pure ()) d
  | _, true => sample (PMF.pure ()) d
  | fuel+1, false => thenBranch P.instrument fun _ =>
      thenBranch Q.instrument (cleanup P Q fuel)

/-- The scored 2t measurements followed by the bounded restore phase.
Here t is pairs+1, so the scored block is nonempty. -/
def workEstimator (P Q : Projection d) (pairs : ℕ) :
    Instrument (Fin (2*(pairs+1)) → Bool) d :=
  OwfCommit.RecorderInstrument.keepLabel (alternation (2*(pairs+1)) P Q)
    fun h => cleanup P Q (pairs+1) (h ⟨2*(pairs+1)-1,by omega⟩)

theorem workEstimator_trace (P Q : Projection d) (pairs : ℕ)
    (h : Fin (2*(pairs+1)) → Bool) (ρ : Operator d) :
    (branchOperator (workEstimator P Q pairs) h ρ).trace =
      (branchOperator (alternation (2*(pairs+1)) P Q) h ρ).trace := by
  have result := congrArg Matrix.trace
    (OwfCommit.RecorderInstrument.keepLabel_at (alternation (2*(pairs+1)) P Q)
      (fun h => cleanup P Q (pairs+1) (h ⟨2*(pairs+1)-1,by omega⟩)) h (unitReference ρ))
  rw [OwfCommit.RecorderInstrument.trace_unit] at result
  simpa only [workEstimator,unitReference_branch,OwfCommit.V19RetainedWorkspace.unitTrace] using result

/-- The exact first moment of the physical scored history, including the
cleanup branches. The input matrix may be subnormalized. -/
theorem workEstimator_mean {a : ℕ} (P Q : Projection d) (pairs : ℕ)
    (J : Matrix (Fin d) (Fin a) ℂ) (ρ : Operator a)
    (onB : Q.op * J = J) (iso : Jᴴ * J = 1) :
    (∑ h : Fin (2*(pairs+1)) → Bool,
      (2 * (repetitions (2*(pairs+1)) true h : ℂ) / (2*(pairs+1) : ℕ) - 1/2) *
        (branchOperator (workEstimator P Q pairs) h (J*ρ*Jᴴ)).trace) =
      2 * ((Jᴴ*P.op*J)*ρ).trace - ρ.trace/2 := by
  simp only [workEstimator_trace,alternation_history]
  exact Alternating.mean_initialized P.op Q.op J ρ P.idem Q.idem onB Q.adjoint (by omega) iso

section InputAndDiscard

private theorem product_indices {M : Type} [AddCommMonoid M] {m n : ℕ}
    (f : Fin m → Fin n → M) :
    (∑ k : Fin (m*n), f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      ∑ i, ∑ j, f i j := by
  rw [← (finProdFinEquiv : Fin m × Fin n ≃ _).sum_comp]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]

/-- Initialize once and discard just the ancillary output of every
recorded branch. The recorded label and its conditional state are retained. -/
def surround {X : Type} [Fintype X] {a e : ℕ} (discard : OutputChannel.Channel e a)
    (J : Matrix (Fin e) (Fin a) ℂ) (iso : Jᴴ * J = 1) (I : Instrument X e) :
    Instrument X a where
  rank x := I.rank x * discard.rank
  kraus x k := discard.kraus (finProdFinEquiv.symm k).2 * I.kraus x (finProdFinEquiv.symm k).1 * J
  complete := by
    have atLabel (x : X) :
        (∑ k : Fin (I.rank x * discard.rank),
          (discard.kraus (finProdFinEquiv.symm k).2 * I.kraus x (finProdFinEquiv.symm k).1 * J)ᴴ *
          (discard.kraus (finProdFinEquiv.symm k).2 * I.kraus x (finProdFinEquiv.symm k).1 * J)) =
        Jᴴ * (∑ j, (I.kraus x j)ᴴ * I.kraus x j) * J := by
      rw [product_indices (fun j k => (discard.kraus k * I.kraus x j * J)ᴴ *
        (discard.kraus k * I.kraus x j * J)),Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = Jᴴ * (I.kraus x j)ᴴ * (∑ k, (discard.kraus k)ᴴ * discard.kraus k) * I.kraus x j * J := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = _ := by rw [discard.complete,Matrix.mul_one,Matrix.mul_assoc Jᴴ]
    simp only [atLabel,← Matrix.sum_mul,← Matrix.mul_sum,I.complete,Matrix.mul_one,iso]

theorem surround_branch {X : Type} [Fintype X] {a e : ℕ} (discard : OutputChannel.Channel e a)
    (J : Matrix (Fin e) (Fin a) ℂ) (iso : Jᴴ * J = 1) (I : Instrument X e) (x : X) (ρ : Operator a) :
    branchOperator (surround discard J iso I) x ρ =
      discard.apply (branchOperator I x (J*ρ*Jᴴ)) := by
  unfold branchOperator
  change (∑ k : Fin (I.rank x * discard.rank),
    (discard.kraus (finProdFinEquiv.symm k).2 * I.kraus x (finProdFinEquiv.symm k).1 * J) * ρ *
      (discard.kraus (finProdFinEquiv.symm k).2 * I.kraus x (finProdFinEquiv.symm k).1 * J)ᴴ) = _
  rw [product_indices (fun j k => (discard.kraus k * I.kraus x j * J) * ρ *
    (discard.kraus k * I.kraus x j * J)ᴴ),Finset.sum_comm]
  simp only [OutputChannel.Channel.apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]

private theorem law_real {X : Type} [Fintype X] {a : ℕ} (I : Instrument X a) (x : X) (ρ : State a) :
    (Quantum.law I ρ x).toReal = (branchOperator I x ρ.density).trace.re := by
  have pos : (branchOperator I x ρ.density).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => ρ.positive.mul_mul_conjTranspose_same (I.kraus x j)
  rw [Quantum.law_apply,← branchOperator, ENNReal.toReal_ofReal (Complex.nonneg_iff.mp pos.trace_nonneg).1]

private theorem historyLaw_mean {a e : ℕ} (P Q : Projection e) (pairs : ℕ)
    (discard : OutputChannel.Channel e a) (J : Matrix (Fin e) (Fin a) ℂ) (ρ : State a)
    (onB : Q.op * J = J) (iso : Jᴴ * J = 1) :
    SourceRepairCost.expectation (Quantum.law (surround discard J iso (workEstimator P Q pairs)) ρ)
      (fun h => 2 * (repetitions (2*(pairs+1)) true h : ℝ) / (2*(pairs+1) : ℕ) - 1/2) =
      2 * ((Jᴴ*P.op*J)*ρ.density).trace.re - 1/2 := by
  have algebra := congrArg Complex.re (workEstimator_mean P Q pairs J ρ.density onB iso)
  have coefficient (h : Fin (2*(pairs+1)) → Bool) :
      (2 * (repetitions (2*(pairs+1)) true h : ℂ) / (2*(pairs+1) : ℕ) - 1/2) =
        ((2 * (repetitions (2*(pairs+1)) true h : ℝ) / (2*(pairs+1) : ℕ) - 1/2 : ℝ) : ℂ) := by
    push_cast
    rfl
  simp only [coefficient,ρ.normalized,Complex.sub_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.div_re,Complex.one_re,Complex.one_im] at algebra
  change _ = 2 * ((Jᴴ*P.op*J)*ρ.density).trace.re - 1/2
  unfold SourceRepairCost.expectation
  simp only [law_real,surround_branch,OutputChannel.Channel.trace_apply]
  simpa [mul_comm] using algebra

end InputAndDiscard

namespace Layout

open ClassicalInteraction Matrix V19NativeGuessRepair
open scoped Kronecker

noncomputable section

/-- The first coordinate is the original system; the other two form the ancillary register. -/
def layout (d w : ℕ) : Fin (d * (3 * w)) ≃ Flagged (d * w) :=
  finProdFinEquiv.symm.trans <|
    ((Equiv.refl (Fin d)).prodCongr (finProdFinEquiv.symm :
      Fin (3 * w) ≃ Fin 3 × Fin w)).trans <|
      (Equiv.prodAssoc (Fin d) (Fin 3) (Fin w)).symm.trans <|
        ((Equiv.prodComm (Fin d) (Fin 3)).prodCongr (Equiv.refl (Fin w))).trans <|
          (Equiv.prodAssoc (Fin 3) (Fin d) (Fin w)).trans <|
            (Equiv.refl (Fin 3)).prodCongr finProdFinEquiv

def inputLayout (d : ℕ) : Fin d ≃ Padded d where
  toFun i := (0,i)
  invFun i := i.2
  left_inv := fun _ => rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

variable {d : ℕ} (G : V19PhysicalReadout.Dilation d)

def J : Matrix (Fin (d * (3 * G.workspace))) (Fin d) ℂ :=
  (V19NativeGuessRepair.init G).submatrix (layout d G.workspace) (inputLayout d)

def P : Operator (d * (3 * G.workspace)) :=
  (projectA G).submatrix (layout d G.workspace) (layout d G.workspace)

def Q : Operator (d * (3 * G.workspace)) :=
  (projectB G).submatrix (layout d G.workspace) (layout d G.workspace)

theorem J_iso : (J G)ᴴ * J G = 1 := by
  rw [J, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ (inputLayout d) (layout d G.workspace) (inputLayout d),
    V19NativeGuessRepair.init_iso, Matrix.submatrix_one_equiv]
theorem P_adjoint : (P G)ᴴ = P G := by
  simp only [P, Matrix.conjTranspose_submatrix, projectA_adjoint]

theorem P_squared : P G * P G = P G := by
  simp only [P, Matrix.submatrix_mul_equiv, projectA_squared]

theorem Q_adjoint : (Q G)ᴴ = Q G := by
  simp only [Q, Matrix.conjTranspose_submatrix, projectB_adjoint]

theorem Q_squared : Q G * Q G = Q G := by
  simp only [Q, Matrix.submatrix_mul_equiv, projectB_squared]

theorem Q_eq : Q G = J G * (J G)ᴴ := by
  rw [Q, projectB, J, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ (layout d G.workspace) (inputLayout d) (layout d G.workspace)]
theorem Q_J : Q G * J G = J G := by
  rw [Q_eq, Matrix.mul_assoc, J_iso, Matrix.mul_one]

theorem compression :
    (J G)ᴴ * P G * J G =
      (1/4 : ℂ) • (1 : Operator d) + (1/2 : ℂ) • (G.initᴴ * G.accept * G.init) := by
  rw [J, P, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv _ _ (inputLayout d) (layout d G.workspace) (layout d G.workspace),
    Matrix.submatrix_mul_equiv _ _ (inputLayout d) (layout d G.workspace) (inputLayout d),
    test_compression]
  ext i j : 1
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    inputLayout, Equiv.coe_fn_mk, Matrix.one_apply_eq, smul_eq_mul, mul_one]

end

end Layout

/-- The only reported label is the number of repetitions. Ancillas
are discarded after cleanup, while the main register remains available. -/
def estimator (G : V19PhysicalReadout.Dilation d) (pairs : ℕ) :
    Instrument (Option (Fin (2*(pairs+1)+1))) d :=
  let P : Projection _ := ⟨Layout.P G,Layout.P_adjoint G,Layout.P_squared G⟩
  let Q : Projection _ := ⟨Layout.Q G,Layout.Q_adjoint G,Layout.Q_squared G⟩
  RecorderMarginals.readout
    (surround (OutputChannel.discard d (3*G.workspace)) (Layout.J G) (Layout.J_iso G)
      (workEstimator P Q pairs))
    fun h => some ⟨repetitions (2*(pairs+1)) true h,
      Nat.lt_succ_of_le (repetitions_le _ _ _)⟩

/-- The finite affine estimator's range is the interval used in the
repair bound. The controller's pre-existing abort is scored fairly. -/
def value (pairs : ℕ) : Option (Fin (2*(pairs+1)+1)) → ℝ
  | none => 1/2
  | some k => 2 * k.val / (2*(pairs+1) : ℕ) - 1/2

theorem value_range (pairs : ℕ) (label : Option (Fin (2*(pairs+1)+1))) :
    value pairs label ∈ Set.Icc (-(1/2) : ℝ) (3/2) := by
  cases label with
  | none => norm_num [value]
  | some k =>
    have positive : 0 < ((2*(pairs+1) : ℕ) : ℝ) := by positivity
    have upper : (k.val : ℝ) ≤ ((2*(pairs+1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
    simp only [value, Set.mem_Icc]
    constructor
    · have h : 0 ≤ (2 * (k.val : ℝ)) / (2*(pairs+1) : ℕ) := by positivity
      linarith only [h]
    · have h : (2 * (k.val : ℝ)) / (2*(pairs+1) : ℕ) ≤ 2 :=
        (div_le_iff₀ positive).mpr (by linarith only [upper])
      linarith only [h]

theorem estimator_total (G : V19PhysicalReadout.Dilation d) (pairs : ℕ) (ρ : State d) :
    Quantum.law (estimator G pairs) ρ none = 0 := by
  simp [estimator,V19HeavyWitnessInstrument.law_readout,PMF.map_apply]

/-- Exact unbiasedness of the finite estimator, including its actual
bounded-cleanup output channel. -/
theorem estimator_unbiased (G : V19PhysicalReadout.Dilation d) (pairs : ℕ) (ρ : State d) :
    SourceRepairCost.expectation (Quantum.law (estimator G pairs) ρ) (value pairs) =
      OpeningHybrid.born (G.initᴴ * G.accept * G.init) ρ.density := by
  let P : Projection (d*(3*G.workspace)) := ⟨Layout.P G,Layout.P_adjoint G,Layout.P_squared G⟩
  let Q : Projection (d*(3*G.workspace)) := ⟨Layout.Q G,Layout.Q_adjoint G,Layout.Q_squared G⟩
  let drop := OutputChannel.discard d (3*G.workspace)
  let read := fun h : Fin (2*(pairs+1)) → Bool =>
    some (⟨repetitions (2*(pairs+1)) true h,Nat.lt_succ_of_le (repetitions_le _ _ _)⟩ :
      Fin (2*(pairs+1)+1))
  change SourceRepairCost.expectation
    (Quantum.law (RecorderMarginals.readout
      (surround drop (Layout.J G) (Layout.J_iso G) (workEstimator P Q pairs)) read) ρ) (value pairs) = _
  rw [V19HeavyWitnessInstrument.law_readout,SourceRepairCost.expectation_map]
  simp only [Function.comp_def,read,value]
  rw [historyLaw_mean P Q pairs drop (Layout.J G) ρ (Layout.Q_J G) (Layout.J_iso G)]
  change 2 * (((Layout.J G)ᴴ * Layout.P G * Layout.J G) * ρ.density).trace.re - 1/2 = _
  rw [Layout.compression]
  simp only [OpeningHybrid.born,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_add,Matrix.trace_smul,ρ.normalized,smul_eq_mul,mul_one]
  rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by
        simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat],
    show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by
      simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

namespace Native

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments CompilerTarget
open V19PublicKey InstrumentDilation
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

open private OwfCommit.V19GuessEffect.hermitianPart OwfCommit.V19GuessEffect.hermitian_part
  OwfCommit.V19GuessEffect.born_part OwfCommit.V19GuessEffect.positive_of_born
  OwfCommit.V19GuessEffect.one_sub_born OwfCommit.V19GuessEffect.other_atom from V19GuessEffect
open private OwfCommit.V19NativeGuessRepair.readEffect_sqrt from V19NativeGuessRepair

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f

variable (normal : (A I f).normal n = true)
  (c : Fin ((A I f).componentsPred n+1)) (i : Fin ((A I f).copies.count n))
  (negate : Bool) (t : Transcript) (ctrl : C.Control)

private abbrev rawEffect : Operator C.memory :=
  V19SourceGuessEffect.mixedEffect I f n (rule I f) normal i negate c
    (V19FreshParent.parentTapeLaw I f n normal i) t ctrl

private abbrev score :=
  V19HeavySourceRepairLaw.nativeTest I f C n normal c i negate t ctrl

/-- The correct-guess effect at the source cut, before the fresh parent
coins. Taking the Hermitian part preserves its actual Born score. -/
def sourceGuessEffect : Operator C.memory :=
  OwfCommit.V19GuessEffect.hermitianPart (rawEffect I f C n normal c i negate t ctrl)

theorem sourceGuessEffect_atom (s : State C.memory) :
    CompilerTarget.probability (score I f C n normal c i negate t ctrl s) =
      OpeningHybrid.born (sourceGuessEffect I f C n normal c i negate t ctrl) s.density := by
  rw [sourceGuessEffect, OwfCommit.V19GuessEffect.born_part _ _ s.positive.1]
  exact V19HeavySourceRepairLaw.nativeTest_born I f C n normal c i negate t ctrl s

theorem sourceGuessEffect_pos :
    (sourceGuessEffect I f C n normal c i negate t ctrl).PosSemidef := by
  apply OwfCommit.V19GuessEffect.positive_of_born _ (OwfCommit.V19GuessEffect.hermitian_part _)
  intro s
  change 0 ≤ OpeningHybrid.born (sourceGuessEffect I f C n normal c i negate t ctrl) s.density
  rw [← sourceGuessEffect_atom]
  exact ENNReal.toReal_nonneg

theorem sourceGuessEffect_complement :
    (1 - sourceGuessEffect I f C n normal c i negate t ctrl).PosSemidef := by
  apply OwfCommit.V19GuessEffect.positive_of_born _
    (Matrix.isHermitian_one.sub (OwfCommit.V19GuessEffect.hermitian_part _))
  intro s
  change 0 ≤ OpeningHybrid.born (1 - sourceGuessEffect I f C n normal c i negate t ctrl) s.density
  rw [← OwfCommit.V19GuessEffect.one_sub_born _ _ s.normalized, ← sourceGuessEffect_atom]
  change 0 ≤ 1 - ((score I f C n normal c i negate t ctrl s) true).toReal
  rw [← OwfCommit.V19GuessEffect.other_atom]
  exact ENNReal.toReal_nonneg

/-- The Boolean instrument with the actual unrecorded continuation score. -/
def sourceGuessingInstrument : Instrument Bool C.memory :=
  OpeningHybrid.instrument (sourceGuessEffect I f C n normal c i negate t ctrl)
    (sourceGuessEffect_pos I f C n normal c i negate t ctrl)
    (sourceGuessEffect_complement I f C n normal c i negate t ctrl)

theorem sourceGuessingInstrument_effect :
    readEffect (sourceGuessingInstrument I f C n normal c i negate t ctrl) true =
      sourceGuessEffect I f C n normal c i negate t ctrl := by
  rw [sourceGuessingInstrument,OwfCommit.V19NativeGuessRepair.readEffect_sqrt]

/-- Finite reversible realization of the source effect. -/
def sourceGuessDilation : V19PhysicalReadout.Dilation C.memory :=
  let J := sourceGuessingInstrument I f C n normal c i negate t ctrl
  V19InstrumentReflection.gates J (unitary J) true

theorem sourceGuessDilation_compression :
    let G := sourceGuessDilation I f C n normal c i negate t ctrl
    G.initᴴ * G.accept * G.init = sourceGuessEffect I f C n normal c i negate t ctrl := by
  let J := sourceGuessingInstrument I f C n normal c i negate t ctrl
  change (V19InstrumentReflection.gates J (unitary J) true).initᴴ *
    (V19InstrumentReflection.gates J (unitary J) true).accept *
    (V19InstrumentReflection.gates J (unitary J) true).init = _
  rw [V19InstrumentReflection.compression J (unitary J) (unitary_initialized J)]
  exact sourceGuessingInstrument_effect I f C n normal c i negate t ctrl

/-- The finite numerical estimator of the unrecorded native source score. -/
def sourceEstimate (pairs : ℕ) : Instrument (Option (Fin (2*(pairs+1)+1))) C.memory :=
  estimator (sourceGuessDilation I f C n normal c i negate t ctrl) pairs

theorem sourceEstimate_unbiased (pairs : ℕ) (ρ : State C.memory) :
    SourceRepairCost.expectation
      (Quantum.law (sourceEstimate I f C n normal c i negate t ctrl pairs) ρ) (value pairs) =
      CompilerTarget.probability (score I f C n normal c i negate t ctrl ρ) := by
  unfold sourceEstimate
  rw [estimator_unbiased,sourceGuessDilation_compression,sourceGuessEffect_atom]

theorem installed_unbiased {sites padded seeds indices fingerprints : ℕ} {Image : Type}
    (pairs : ℕ)
    (ops : Recorder.Operations sites padded C.memory (2*(pairs+1)+1) seeds indices fingerprints Image)
    (installed : ops.estimate = sourceEstimate I f C n normal c i negate t ctrl pairs)
    (s : Recorder.Memory C.memory) :
    SourceRepairCost.expectation (V19HeavySourceRepairLaw.first ops s) (value pairs) =
      CompilerTarget.probability (V19HeavySourceRepairLaw.fairScore
        (score I f C n normal c i negate t ctrl) s) := by
  cases h : s.alive with
  | false =>
    simp only [V19HeavySourceRepairLaw.first,V19HeavySourceRepairLaw.fairScore,h,
      Bool.false_eq_true,ite_false,SourceRepairCost.expectation_pure,value]
    norm_num [CompilerTarget.probability,PMF.uniformOfFintype_apply]
  | true =>
    simp only [V19HeavySourceRepairLaw.first,V19HeavySourceRepairLaw.fairScore,h,ite_true,installed]
    exact sourceEstimate_unbiased I f C n normal c i negate t ctrl pairs s.state

end

end Native

namespace FixedSeed

open SourceStopExecution SourceStopExecution.Recorder V19HeavySourceRepairLaw
open SourceRepairCost
open scoped Classical

noncomputable section

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

/-- The physical cycle with its fingerprint seed fixed. The estimate, coarse outcome,
and repair flag carry their original weights, including all aborts. -/
private def afterFirst (s : Memory d) (c : Fin padded) (g : Fin seeds) :
    Label estimates → PMF (Outcome estimates seeds indices fingerprints)
    | none => PMF.pure none
    | some e =>
      (Quantum.law (Quantum.measure (R.read c g)) (R.prepared s.state e)).bind fun z =>
        (Quantum.law (R.repair e c g z) (R.repairedInput s.state e c g z)).map
          (fun ok => some (e, g, z, ok))

def drawSeed (s : Memory d) (c : Fin padded) (g : Fin seeds) :
    PMF (Outcome estimates seeds indices fingerprints) :=
  (first R s).bind (afterFirst R s c g)

variable [Nonempty (Fin seeds)]

theorem draw_seed_mixture (s : Memory d) (c : Fin padded) :
    R.draw s c = (PMF.uniformOfFintype (Fin seeds)).bind (drawSeed R s c) := by
  classical
  let U := PMF.uniformOfFintype (Fin seeds)
  change R.draw s c = U.bind (fun g => (first R s).bind (afterFirst R s c g))
  rw [PMF.bind_comm U (first R s)]
  cases h : s.alive with
  | false => simp [Operations.draw, first, h, afterFirst, U, PMF.bind_const]
  | true =>
    simp only [Operations.draw, first, h, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    congr 1
    funext o
    cases o <;> simp [afterFirst, U, PMF.bind_const]

/-- Draw and repair with a fixed seed, then apply the very same actual estimate. -/
def repairedPairSeed (s : Memory d) (c : Fin padded) (g : Fin seeds) :
    PMF (Label estimates × Label estimates) :=
  (drawSeed R s c g).bind fun o => (first R (R.advance s c o)).map (o.map Prod.fst, ·)

theorem repairedPair_seed_mixture (s : Memory d) (c : Fin padded) :
    repairedPair R s c = (PMF.uniformOfFintype (Fin seeds)).bind (repairedPairSeed R s c) := by
  rw [repairedPair, draw_seed_mixture, PMF.bind_bind]
  rfl

private theorem event_expectation {A : Type} [Fintype A] (μ : PMF A) (ok : A → Prop) :
    eventProb μ ok = expectation μ (fun a => if ok a then 1 else 0) := by
  classical
  simp only [eventProb, expectation]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ok a <;> simp [h]

/-- CMSZ is applied to the coarse projector for each fixed seed separately.
A uniform mixture has the same upper bound, without a multiplicative seed count. -/
theorem repairedPair_tail_of_fixed_seed (s : Memory d) (c : Fin padded)
    (bad : Label estimates × Label estimates → Prop) {tail : ℝ}
    (perSeed : ∀ g, eventProb (repairedPairSeed R s c g) bad ≤ tail) :
    eventProb (repairedPair R s c) bad ≤ tail := by
  classical
  let μ := PMF.uniformOfFintype (Fin seeds)
  rw [repairedPair_seed_mixture, event_expectation, expectation_bind, ← expectation_const μ tail]
  simp only [expectation]
  apply Finset.sum_le_sum
  intro g _
  have compare := perSeed g
  rw [event_expectation, expectation] at compare
  exact mul_le_mul_of_nonneg_left compare ENNReal.toReal_nonneg

theorem cardinal_fixed_seed_record (indices fingerprints : ℕ) :
    Fintype.card (Record indices fingerprints) = indices * fingerprints + 1 := by
  simp [Record]

private theorem eventProb_map {A B : Type} [Fintype A] [Fintype B] (μ : PMF A)
    (f : A → B) (ok : B → Prop) : eventProb (μ.map f) ok = eventProb μ (fun a => ok (f a)) := by
  rw [event_expectation, event_expectation, expectation_map]
  rfl

/-- ValEst reports twice the raw repetition fraction minus one half.
The same bad event therefore uses twice the raw tolerance and the same probability. -/
theorem affine_pair_tail {A B : Type} [Fintype A] [Fintype B]
    (μ : PMF (A × A)) (encode : A → B) (value : B → ℝ) (raw : A → ℝ)
    (decode : ∀ a, value (encode a) = 2*raw a - 1/2) (ε : ℝ) :
    eventProb (μ.map (fun a => (encode a.1, encode a.2)))
      (fun a => 2*ε < |value a.1 - value a.2|) =
    eventProb μ (fun a => ε < |raw a.1 - raw a.2|) := by
  rw [eventProb_map]
  apply congrArg (eventProb μ)
  funext a
  apply propext
  simp only [decode]
  rw [show 2*raw a.1 - 1/2 - (2*raw a.2 - 1/2) = 2 * (raw a.1 - raw a.2) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_lt_mul_iff_right₀ (by norm_num)

end

end FixedSeed

namespace Terminal

open SourceStopExecution SourceStopExecution.Recorder V19HeavySourceRepairLaw
open SourceRepairCost SourceRootReadout ClassicalInteraction ProverInstruments CompilerTarget Matrix
open scoped Classical

noncomputable section

open private OwfCommit.V19HeavySourceRepairLaw.terminalScore_expectation
  OwfCommit.V19HeavySourceRepairLaw.capture_loss from V19HeavySourceRepairLaw
open private OwfCommit.V19SourceGuessEffect.born_scale from V19SourceGuessEffect

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

private def outcomeEffect (E : Operator d) (a : Label estimates) : Operator d :=
  a.elim ((1/2 : ℝ) • 1) (fun _ => E)

/-- Each branch contributes the original probability times the continuation score.
An estimate abort contributes the fair-guess value rather than a renormalization. -/
theorem terminalScore_born (ρ : State d) (test : State d → PMF Bool) (E : Operator d)
    (realizes : ∀ σ, probability (test σ) = OpeningHybrid.born E σ.density) :
    probability ((R.stopEstimate ⟨true,ρ⟩).bind (terminalScore test)) =
      ∑ a : Label estimates, OpeningHybrid.born (outcomeEffect E a)
        (branchOperator R.estimate a ρ.density) := by
  refine (OwfCommit.V19HeavySourceRepairLaw.terminalScore_expectation R ⟨true,ρ⟩ test).trans ?_
  simp only [expectation, first, ite_true]
  apply Finset.sum_congr rfl
  intro a _
  rw [branchOperator, ← Quantum.posterior_weight, ← OwfCommit.V19SourceGuessEffect.born_scale]
  congr 1
  cases a with
  | none =>
    simp only [fairScore, postEstimate, Bool.false_eq_true, ite_false, outcomeEffect, Option.elim_none]
    change ((PMF.uniformOfFintype Bool) true).toReal = _
    unfold OpeningHybrid.born
    norm_num [PMF.uniformOfFintype_apply, Matrix.smul_mul,Matrix.trace_smul,(Quantum.posterior R.estimate ρ none).normalized]
  | some a =>
    exact realizes (Quantum.posterior R.estimate ρ (some a))

/-- The numerical ValEst has no estimate abort, so its stopping probe is exactly
the continuation score on the state after forgetting the estimate label. -/
theorem terminalScore_of_total (ρ : State d) (test : State d → PMF Bool) (E : Operator d)
    (realizes : ∀ σ, probability (test σ) = OpeningHybrid.born E σ.density)
    (total : Quantum.law R.estimate ρ none = 0) :
    probability ((R.stopEstimate ⟨true,ρ⟩).bind (terminalScore test)) =
      OpeningHybrid.born E (∑ a : Label estimates, branchOperator R.estimate a ρ.density) := by
  rw [terminalScore_born R ρ test E realizes]
  change _ = (E * ∑ a : Label estimates, branchOperator R.estimate a ρ.density).trace.re
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases a with
  | none =>
    have zz : branchOperator R.estimate none ρ.density = 0 := by
      rw [branchOperator, ← Quantum.posterior_weight, total]
      simp
    rw [zz]
    simp [OpeningHybrid.born]
  | some a => rfl

/-- Apply CMSZ 4.9(v) in its one-sided nonselective-channel form.
This does not require the terminal repeat-estimate tail. -/
theorem terminalLoss_of_channel (ρ : State d) (test : State d → PMF Bool) (E : Operator d) (δ : ℝ)
    (realizes : ∀ σ, probability (test σ) = OpeningHybrid.born E σ.density)
    (total : Quantum.law R.estimate ρ none = 0)
    (channel : OpeningHybrid.born E ρ.density -
      OpeningHybrid.born E (∑ a : Label estimates, branchOperator R.estimate a ρ.density) ≤ δ) :
    probability (fairScore test ⟨true,ρ⟩) -
      probability ((R.stopEstimate ⟨true,ρ⟩).bind (terminalScore test)) ≤ δ := by
  rw [terminalScore_of_total R ρ test E realizes total]
  simpa [fairScore, realizes] using channel

/-- Keep the cycle's actual joint error event, but spend the one-sided
CMSZ channel budget at the terminal estimate. -/
theorem capture_le_with_channel {T : ℕ} [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (s : Memory d) (test : State d → PMF Bool) (P : Operator d) (value : Label estimates → ℝ)
    {η δ b : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (range : ∀ a, value a ∈ Set.Icc (-(1/2) : ℝ) (3/2))
    (unbiased : ∀ p, expectation (first R p) value = CompilerTarget.probability (fairScore test p))
    (afterRepair : ∀ p c, eventProb (repairedPair R p c)
      (fun a => 2*η < |value a.1 - value a.2|) ≤ b)
    (realizes : ∀ σ, probability (test σ) = OpeningHybrid.born P σ.density)
    (total : ∀ ρ, Quantum.law R.estimate ρ none = 0)
    (channel : ∀ ρ : State d, OpeningHybrid.born P ρ.density -
      OpeningHybrid.born P (∑ a : Label estimates, branchOperator R.estimate a ρ.density) ≤ δ) :
    probability (fairScore test s) - probability (capturedScore (T := T) R s test) ≤
      ((T-1 : ℕ) : ℝ) * (2*η+2*b) + δ := by
  refine OwfCommit.V19HeavySourceRepairLaw.capture_loss R s test
    (show 0 ≤ 2*η+2*b by linarith only [hη,hb]) ?_ ?_
  · intro p c
    have step := estimateDifference_le (repairedPair R p c) value range
      (show 0 ≤ 2*η by linarith only [hη]) (afterRepair p c)
    rw [repairedPair_first, repairedPair_second, expectation_bind, unbiased] at step
    simp_rw [unbiased] at step
    exact step
  · rintro ⟨alive,ρ⟩
    cases alive
    · simpa [fairScore, Operations.stopEstimate, terminalScore] using hδ
    · exact terminalLoss_of_channel R ρ test P δ realizes (total ρ) (channel ρ)

end

end Terminal

end
end OwfCommit.V19HeavySourceEstimate
