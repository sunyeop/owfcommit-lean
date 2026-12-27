import OwfCommit.Model.ClassicalMessageTheorem

/-!
# The computational interfaces require semantic hypotheses

The raw structures admit an evaluator and inverter class that mistakenly
classifies a constant family as one-way. Independently, the receiver-view
field can return the committed bit for every protocol. This file proves that
the universal closure of `MainClaim` over those raw structures is false.
-/

namespace OwfCommit

open Filter
open scoped ENNReal ComplexOrder Topology

namespace ModelAdequacy

private def constantFamily : FunctionFamily (fun _ => 1) := fun _ _ _ => false

/-- The sole inverter aborts on every input. All program types are inhabited. -/
noncomputable def abortOnlyComputation : ComputationModel (fun _ => 1) where
  ClassicalP := Unit
  eval := fun _ => constantFamily
  UniformQPT := Unit
  run := fun _ _ _ => PMF.pure none

private theorem constantFamily_isPostQuantumOWF :
    IsPostQuantumOWF abortOnlyComputation constantFamily where
  outputLength := ⟨1, 0, by simp⟩
  computable := ⟨(), rfl⟩
  oneWay := by
    intro A
    have hzero : inversionProbability constantFamily (abortOnlyComputation.run A) =
        0 := by
      funext n
      simp [inversionProbability, abortOnlyComputation]
    rw [hzero]
    exact Asymptotics.superpolynomialDecay_zero _ _

private def encodedBit (b : Bool) : Operator 2 :=
  Matrix.diagonal fun i => if i = (if b then 1 else 0) then 1 else 0

private def bitViews : ReceiverViews where
  dim := 2
  state := encodedBit
  positive b := Matrix.PosSemidef.diagonal fun i => by
    by_cases hi : i = (if b then (1 : Fin 2) else 0) <;> simp [hi]
  normalized b := by
    cases b <;> simp [encodedBit]

private theorem bitViews_distance_pos : 0 < bitViews.traceDistance := by
  let h := (bitViews.positive false).isHermitian.sub (bitViews.positive true).isHermitian
  have hdiff : bitViews.state false - bitViews.state true ≠ 0 := by
    intro heq
    have hentry := congrArg (fun M : Operator 2 => M 0 0) heq
    change encodedBit false 0 0 - encodedBit true 0 0 = 0 at hentry
    norm_num [encodedBit] at hentry
  have hnonzero : h.eigenvalues ≠ 0 := h.eigenvalues_eq_zero_iff.not.mpr hdiff
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hnonzero
  have habs : 0 < |h.eigenvalues i| := abs_pos.mpr hi
  change 0 < ENNReal.ofReal ((∑ j, |h.eigenvalues j|) / 2)
  exact ENNReal.ofReal_pos.mpr (div_pos
    (habs.trans_le (Finset.single_le_sum (fun j _ => abs_nonneg (h.eigenvalues j))
      (Finset.mem_univ i))) (by norm_num))

private def zeroOpeningTest : OpeningTest where
  dim := 1
  transcript := fun _ => []
  bit := fun _ => false
  witness := fun _ => []
  state := 0
  effect := 0
  state_pos := Matrix.PosSemidef.zero
  trace_le_one := by simp
  effect_pos := Matrix.PosSemidef.zero
  effect_le_one := by simpa using (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ))
  classical_state := by simp
  classical_effect := by simp

/-- All protocols count as efficient. The single receiver is assigned two
orthogonal views regardless of what the protocol sends. -/
def bitLeakingExecution : ExecutionModel where
  uniformClassicalP := fun _ => True
  Receiver := fun _ => Unit
  views := fun _ _ _ => bitViews
  Attack := Unit
  openingTest := fun _ _ _ => zeroOpeningTest

theorem bitLeakingExecution_not_hiding (P : BitProtocol) :
    ¬ StatisticallyHiding bitLeakingExecution P := by
  rintro ⟨ε, hε, hview⟩
  have hlim : Tendsto ε atTop (𝓝 0) := by simpa using hε 0
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const bitViews_distance_pos).exists
  exact (not_lt_of_ge (hview n ())) hn

/-- This execution model invalidates the implication for any computational
model supplying a post-quantum one-way function. -/
theorem not_mainClaim_for_bitLeakingExecution {d : ℕ → ℕ} {M : ComputationModel d}
    {f : FunctionFamily d} (hf : IsPostQuantumOWF M f) : ¬ MainClaim M bitLeakingExecution := by
  intro claim
  obtain ⟨P, _, _, hhiding, _⟩ := claim f hf
  exact bitLeakingExecution_not_hiding P hhiding

theorem mainClaim_counterexample : ¬ MainClaim abortOnlyComputation bitLeakingExecution :=
  not_mainClaim_for_bitLeakingExecution constantFamily_isPostQuantumOWF

private def rejecting : BitProtocol where
  rounds _ := 0
  senderCoins _ := 0
  receiverCoins _ := 0
  send _ _ _ _ := []
  reply _ _ _ _ := []
  openBit _ _ _ _ := []
  verify _ _ _ _ := false

/-- Keep the operational quantum receiver unchanged. The unqualified
sender interface permits an inhabited efficient protocol class containing
only the always-reject verifier. It has no closure under construction. -/
private def restricted : SenderSemantics where
  uniformClassicalP p := p = rejecting
  Attack := Unit
  openingTest _ _ _ := zeroOpeningTest

theorem sender_interface_counterexample {d} {M : ComputationModel d} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF M f) :
    ∃ B : SenderSemantics, (∃ P, B.uniformClassicalP P) ∧ ¬ MainClaim M B.execution := by
  refine ⟨restricted, ⟨rejecting,rfl⟩,?_⟩
  intro claim
  obtain ⟨P,eff,correct,_⟩ := claim f hf
  have same : P = rejecting := eff
  subst P
  have check := correct 0 false (fun _ => false) (fun _ => false)
  contradiction

end ModelAdequacy

theorem not_mainClaim_for_arbitrary_models :
    ¬ (∀ {d : ℕ → ℕ} (M : ComputationModel d) (E : ExecutionModel), MainClaim M E) := by
  intro claim
  exact ModelAdequacy.mainClaim_counterexample
    (claim ModelAdequacy.abortOnlyComputation ModelAdequacy.bitLeakingExecution)

end OwfCommit
