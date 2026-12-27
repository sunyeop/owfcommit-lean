import OwfCommit.Arguments.Verifiers.ActiveVerifierQuantum

/-! In the honest execution the chosen challenge is handled and the finite
word acts on the verifier memory, with the reference carried through. -/
namespace OwfCommit.ActiveVerifier

open Matrix ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition RepeatedChannels RewindCircuit VerifiedSimulation
open scoped BigOperators Classical ComplexOrder Matrix.Norms.L2Operator

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

attribute [local irreducible] ClassicalInteraction.Instrument.branch OperationalVerifier.actual

open private OwfCommit.ActiveVerifier.trial from OwfCommit.Arguments.Verifiers.ActiveVerifier
open private OwfCommit.VerifierScopeWitness.mix_constant from OwfCommit.Model.VerifierScopeWitness
open private OwfCommit.VerifiedSimulation.Replies.measuredFull OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation

theorem honest_channel (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) (C : Cycle J.h)
    (valid : IsCycle C) (contains : Contains J.graph C) {r : ℕ} (ρ : JointOperator J.d r) :
    (SampledHonest.realRound (native width) A P J.n J.h J.graph C J.d J.i).branch () ρ =
      (OperationalVerifier.actual A.channel J.d).branch () ρ := by
  unfold SampledHonest.realRound
  rw [dite_eq_left ⟨valid,contains⟩]
  let I := OperationalVerifier.actual A.channel J.d
  let R := (logic I A.challenge P J.n J.h (width J.n)).replies J.graph
  change (R.sampledHonestInstrument J.graph C valid contains).branch () ρ = I.branch () ρ
  unfold Replies.sampledHonestInstrument
  apply OwfCommit.VerifierScopeWitness.mix_constant
  intro π
  rw [Replies.honestAtPermutation,InstrumentCollection.collect_branch,Fintype.sum_bool]
  let full := OwfCommit.VerifiedSimulation.Replies.measuredFull R J.graph π
  let cycle := OwfCommit.VerifiedSimulation.Replies.measuredCycle R (relabelGraph π J.graph) (relabelCycle π C)
  have F : full.branch true ρ = if false = A.challenge then I.branch () ρ else 0 :=
    OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => OwfCommit.ActiveVerifier.trial ..)
  have K : cycle.branch true ρ = if true = A.challenge then I.branch () ρ else 0 :=
    OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => OwfCommit.ActiveVerifier.trial ..)
  change cycle.branch true ρ + full.branch true ρ = I.branch () ρ
  rw [F,K]
  cases A.challenge <;> simp

private theorem born_of_half {N : NativePrograms} {P : BitProtocol} (S : MeasuredSimulator.Registration N P)
    (A : N.Verifier) (J : Round) (I : Instrument Unit J.d) {r : ℕ}
    (match_eq : ∀ σ : JointOperator J.d r, (N.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true σ =
      (1/2 : ℝ) • I.branch () σ)
    (physical : S.rounds A P J.n J.h J.graph J.d J.i = (S.logical A J).instrument)
    (ρ : JointOperator J.d r)
    (normalized : ρ.trace = 1) (positive : ρ.PosSemidef) (T : Operator (J.d*r))
    (test : T.PosSemidef) (complement : (1-T).PosSemidef) :
    (T * (liftPrivate (ofInstrument (S.rounds A P J.n J.h J.graph J.d J.i)) r).apply
      (jointToOperator ρ)).trace.re =
    (T * jointToOperator (I.branch () ρ)).trace.re := by
  let C := S.logical A J
  let m := jointToOperator ρ
  have faithful (σ : JointOperator J.d r) : C.matchedOutput (jointToOperator σ) =
      jointToOperator ((N.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true σ) := by
    have h := S.dilation.matched A P J.n J.h J.graph J.d J.i r σ
    simpa only [MeasuredSimulator.Registration.dilation,ite_true] using h
  have fair (M : Operator (J.d*r)) (tr : M.trace = 1) : C.matchProbability M = 1/2 := by
    let σ : JointOperator J.d r := M.submatrix finProdFinEquiv finProdFinEquiv
    have flatten : jointToOperator σ = M := by
      ext i j : 1
      change M (finProdFinEquiv (finProdFinEquiv.symm i)) (finProdFinEquiv (finProdFinEquiv.symm j)) = _
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    have norm : σ.trace = 1 := by rwa [← trace_jointToOperator,flatten]
    rw [← flatten,← C.matchedOutput_trace_re,faithful,trace_jointToOperator]
    have total := I.sum_branch_trace σ
    rw [Fintype.sum_unique,norm] at total
    rw [match_eq,Matrix.trace_smul,total]
    norm_num
  have half : ‖QuantumRewinding.compressedEffect (C.J r (J.d*r)) (C.P r (J.d*r)) -
      (1/2 : ℂ) • 1‖ ≤ 0 := by
    apply QuantumRewinding.compressedEffect_error_le _ (C.P_projective r _) le_rfl
    intro x unit
    rw [← C.matchProbability_pure]
    have tr : (densityOf x).trace = 1 := by rw [densityOf_trace,unit]; norm_num
    rw [fair _ tr,sub_self,abs_zero]
  have mpos : m.PosSemidef := jointToOperator_pos positive
  have unit : ‖purify m mpos‖ = 1 := purify_norm _ _ ((trace_jointToOperator ρ).trans normalized)
  have bound := QuantumRewinding.abs_oneRewind_test_sub_matched_le (C.J r (J.d*r))
    (C.P_projective r (J.d*r)) half (C.effect (J.d*r) T) (C.effect_contract _ _ test complement) unit
  rw [← C.purifiedBorn m T mpos,← C.matchedBorn m T mpos,mul_zero] at bound
  have score := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm bound (abs_nonneg _)))
  have scaled : C.matchedOutput m = (1/2 : ℝ) • jointToOperator (I.branch () ρ) := by
    rw [faithful,match_eq]
    rfl
  rw [scaled,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at score
  rw [physical,RoundRealization.referenceChannel_eq]
  linarith only [score]

/-- Every final Born test of the emitted rewind has exactly the honest
probability, including tests entangled with the verifier's reference. -/
theorem exact_born (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) (cycle : Cycle J.h)
    (valid : IsCycle cycle) (contains : Contains J.graph cycle) {r : ℕ} (ρ : JointOperator J.d r)
    (normalized : ρ.trace = 1) (positive : ρ.PosSemidef) (T : Operator (J.d*r))
    (test : T.PosSemidef) (complement : (1-T).PosSemidef) :
    (T * (liftPrivate (ofInstrument ((registration width P).rounds A P J.n J.h J.graph J.d J.i)) r).apply
      (jointToOperator ρ)).trace.re =
    (T * jointToOperator ((SampledHonest.realRound (native width) A P J.n J.h J.graph cycle J.d J.i).branch () ρ)).trace.re := by
  rw [honest_channel width P A J cycle valid contains]
  refine born_of_half (registration width P) A J _ (matched width P A J) ?_ ρ normalized positive T test complement
  simp only [MeasuredSimulator.Registration.rounds,ite_true,PhysicalWorkspace.Program.instrument_eq]
  rfl

end
end OwfCommit.ActiveVerifier

namespace OwfCommit.ActiveVerifierQuantum

open Matrix ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition RepeatedChannels RewindCircuit VerifiedSimulation
open scoped BigOperators Classical ComplexOrder

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

attribute [local irreducible] ClassicalInteraction.Instrument.branch OperationalVerifier.actual

open private OwfCommit.ActiveVerifierQuantum.trial from OwfCommit.Arguments.Verifiers.ActiveVerifierQuantum
open private OwfCommit.VerifierScopeWitness.mix_constant from OwfCommit.Model.VerifierScopeWitness
open private OwfCommit.VerifiedSimulation.Replies.measuredFull OwfCommit.VerifiedSimulation.Replies.measuredCycle
  OwfCommit.VerifiedSimulation.Replies.permutationBranches from OwfCommit.Simulation.VerifiedSimulation

theorem honest_channel (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) (C : Cycle J.h)
    (valid : IsCycle C) (contains : Contains J.graph C) {r : ℕ} (ρ : JointOperator J.d r) :
    (SampledHonest.realRound (native width) A P J.n J.h J.graph C J.d J.i).branch () ρ =
      (OperationalVerifier.actual A.channel J.d).branch () ρ := by
  unfold SampledHonest.realRound
  rw [dite_eq_left ⟨valid,contains⟩]
  let I := OperationalVerifier.actual A.channel J.d
  let R := (logic (d := J.d) A P J.n J.h (width J.n)).replies J.graph
  change (R.sampledHonestInstrument J.graph C valid contains).branch () ρ = I.branch () ρ
  unfold Replies.sampledHonestInstrument
  apply OwfCommit.VerifierScopeWitness.mix_constant
  intro π
  rw [Replies.honestAtPermutation,InstrumentCollection.collect_branch,Fintype.sum_bool]
  let full := OwfCommit.VerifiedSimulation.Replies.measuredFull R J.graph π
  let cycle := OwfCommit.VerifiedSimulation.Replies.measuredCycle R (relabelGraph π J.graph) (relabelCycle π C)
  have F : full.branch true ρ = (challenge A J.d).branch (some false) ρ :=
    OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => OwfCommit.ActiveVerifierQuantum.trial ..)
  have K : cycle.branch true ρ = (challenge A J.d).branch (some true) ρ :=
    OwfCommit.VerifierScopeWitness.mix_constant _ _ _ _ _ (fun _ => OwfCommit.ActiveVerifierQuantum.trial ..)
  change cycle.branch true ρ + full.branch true ρ = I.branch () ρ
  rw [F,K,add_comm,challenge_total]

/-- Exact Born probabilities for the physical verifier whose graph challenge
depends on its quantum workspace measurement. -/
theorem exact_born (width : ℕ → ℕ) (P : BitProtocol) (A : Code) (J : Round) (cycle : Cycle J.h)
    (valid : IsCycle cycle) (contains : Contains J.graph cycle) {r : ℕ} (ρ : JointOperator J.d r)
    (normalized : ρ.trace = 1) (positive : ρ.PosSemidef) (T : Operator (J.d*r))
    (test : T.PosSemidef) (complement : (1-T).PosSemidef) :
    (T * (liftPrivate (ofInstrument ((registration width P).rounds A P J.n J.h J.graph J.d J.i)) r).apply
      (jointToOperator ρ)).trace.re =
    (T * jointToOperator ((SampledHonest.realRound (native width) A P J.n J.h J.graph cycle J.d J.i).branch () ρ)).trace.re := by
  rw [honest_channel width P A J cycle valid contains]
  refine OwfCommit.ActiveVerifier.born_of_half (registration width P) A J _ (matched width P A J) ?_
    ρ normalized positive T test complement
  simp only [MeasuredSimulator.Registration.rounds,ite_true,PhysicalWorkspace.Program.instrument_eq]
  rfl

end
end OwfCommit.ActiveVerifierQuantum
