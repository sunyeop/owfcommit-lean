import OwfCommit.Simulation.MeasuredBranchSimulator

/-! Compare successful Kraus operators on a common discarded register.
The norm estimate uses only the private columns and holds for every reference. -/
namespace OwfCommit.MatchedKrausError
open Matrix ClassicalInteraction OutputChannel RewindCircuit KrausEquality MeasuredRewindError
open scoped Classical ComplexOrder ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator
open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000

open private OwfCommit.RewindCircuit.liftChannel OwfCommit.RewindCircuit.trace_vectorized from OwfCommit.Simulation.RewindCircuit
open private OwfCommit.PaddedSimulatorRound.effect OwfCommit.PaddedSimulatorRound.effect_contract from OwfCommit.Simulation.PaddedSimulatorRound
open private OwfCommit.SZKApproximateRound.clm_sub OwfCommit.SZKApproximateRound.extend_sub from OwfCommit.Simulation.Implementation.ApproximateRound
open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation

def columns {d e w : ℕ} (K : Fin w → Rect d e) : Rect d (e*w) := fun row j =>
  let (a,s) := finProdFinEquiv.symm row
  K s a j

theorem slice {d e w : ℕ} (K : Fin w → Rect d e) (j : Fin w) :
    (discard e w).kraus j * columns K = K j := by
  ext a b : 1
  rw [OwfCommit.InstrumentDilation.discard_slice]
  simp [columns]

private theorem output {d e w r : ℕ} (K : Fin w → Rect d e) (ρ : Operator (d*r)) :
    flattenedAction K ρ = (OwfCommit.RewindCircuit.liftChannel r (discard e w)).apply
      (extend r (columns K) * ρ * (extend r (columns K))ᴴ) := by
  change (∑ j, extend r (K j) * ρ * (extend r (K j))ᴴ) = ∑ j, _
  apply Finset.sum_congr rfl
  intro j _
  rw [← slice K j,extend_mul,Matrix.conjTranspose_mul]
  simp only [OwfCommit.RewindCircuit.liftChannel,Matrix.mul_assoc]

private theorem tested {d e w r : ℕ} (K : Fin w → Rect d e) (ρ : Operator (d*r)) (T : Operator (e*r))
    (pos : ρ.PosSemidef) :
    let z := clm (extend (d*r) (extend r (columns K))) (purify ρ pos)
    (T * flattenedAction K ρ).trace.re =
      (⟪z,OwfCommit.PaddedSimulatorRound.effect (discard e w) (d*r) T z⟫_ℂ).re := by
  dsimp only
  rw [output,Channel.trace_dual,OwfCommit.PaddedSimulatorRound.effect,purify,
    OwfCommit.RewindCircuit.trace_vectorized,sqrt_factor ρ pos]

/-- No factor for the private dimension, the reference, or the number of Kraus
operators enters this bound. For contractions the coefficient is at most two. -/
theorem tested_gap {d e w r : ℕ} (K L : Fin w → Rect d e) (ρ : Operator (d*r)) (T : Operator (e*r))
    (pos : ρ.PosSemidef) (tr : ρ.trace = 1) (ht : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(T * flattenedAction K ρ).trace.re - (T * flattenedAction L ρ).trace.re| ≤
      (‖columns K‖+‖columns L‖)*‖columns K-columns L‖ := by
  let z := purify ρ pos
  let act (A : Rect d (e*w)) := clm (extend (d*r) (extend r A)) z
  have unit : ‖z‖ = 1 := purify_norm _ _ tr
  have bound (A : Rect d (e*w)) : ‖act A‖ ≤ ‖A‖ := by
    refine ((clm (extend (d*r) (extend r A))).le_opNorm z).trans ?_
    rw [unit,mul_one]
    exact (SZKApproximateWord.norm_extend_le (d*r) _).trans (SZKApproximateWord.norm_extend_le r A)
  have delta : act (columns K) - act (columns L) = act (columns K-columns L) := by
    dsimp only [act]
    rw [← _root_.sub_apply,← OwfCommit.SZKApproximateRound.clm_sub,
      ← OwfCommit.SZKApproximateRound.extend_sub,← OwfCommit.SZKApproximateRound.extend_sub]
  rw [tested K ρ T pos,tested L ρ T pos]
  exact (QuantumRewinding.abs_expectation_sub_le _ (OwfCommit.PaddedSimulatorRound.effect_contract
    (discard e w) (d*r) T ht hc) (act (columns K)) (act (columns L))).trans
    (mul_le_mul (add_le_add (bound _) (bound _)) (delta ▸ bound _) (norm_nonneg _) (by positivity))

/-- The two original lists can have different lengths and different bases.
Only their successful columns after relabeling are compared. -/
theorem matchedGap {d w : ℕ} (C D : Circuit d) (K L : Fin w → Operator d)
    (repC : ∀ i j, privateAction (matchedKraus C) (Matrix.single i j 1) = privateAction K (Matrix.single i j 1))
    (repD : ∀ i j, privateAction (matchedKraus D) (Matrix.single i j 1) = privateAction L (Matrix.single i j 1)) :
    MatchedGap C D ((‖columns K‖+‖columns L‖)*‖columns K-columns L‖) := by
  intro r ρ T pos tr ht hc
  rw [matchedOutput_kraus,matchedOutput_kraus,flattened_eq_of_matrixUnits _ _ repC,
    flattened_eq_of_matrixUnits _ _ repD]
  exact tested_gap K L ρ T pos tr ht hc

private theorem gram (K : Fin w → Rect d e) :
    (columns K)ᴴ * columns K = ∑ j, (K j)ᴴ * K j := by
  ext i j : 1
  rw [Matrix.mul_apply,← (finProdFinEquiv : Fin e × Fin w ≃ _).sum_comp,Fintype.sum_prod_type,
    Matrix.sum_apply,Finset.sum_comm]
  simp [columns,Matrix.mul_apply,Matrix.conjTranspose_apply]

private theorem entry (K : Fin w → Rect d e) (i j : Fin d) :
    ((columns K)ᴴ * columns K) i j = (privateAction K (Matrix.single j i 1)).trace := by
  rw [gram,Matrix.sum_apply,Matrix.trace]
  simp only [Matrix.diag_apply,privateAction_matrixUnit,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem channels_gram {d e p : ℕ} (F : Channel e p) (A : Rect d e) :
    (columns (fun j => F.kraus j * A))ᴴ * columns (fun j => F.kraus j * A) = Aᴴ*A := by
  rw [gram]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (F.kraus _)ᴴ]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,F.complete,Matrix.one_mul]

open private OwfCommit.MeasuredGateError.norm_gram from OwfCommit.Circuits.Realization.MeasuredGateError
open private OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul
  OwfCommit.RewindCircuit.projector from OwfCommit.Simulation.RewindCircuit

theorem matched_contraction {d w : ℕ} (C : Circuit d) (K : Fin w → Operator d)
    (rep : ∀ i j, privateAction (matchedKraus C) (Matrix.single i j 1) = privateAction K (Matrix.single i j 1)) :
    ‖columns K‖ ≤ 1 := by
  have same : (columns K)ᴴ * columns K = (columns (matchedKraus C))ᴴ * columns (matchedKraus C) := by
    ext i j : 1
    rw [entry,entry,rep]
  change _ = (columns (fun j => C.finish.kraus j * (C.M*C.forward)))ᴴ *
    columns (fun j => C.finish.kraus j * (C.M*C.forward)) at same
  rw [channels_gram] at same
  have sq := congrArg (fun A : Operator d => ‖A‖) same
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,Matrix.l2_opNorm_conjTranspose_mul_self] at sq
  have proj : ‖C.M‖ ≤ 1 := by
    change ‖Matrix.diagonal (fun i => if C.matchFlag i then (1 : ℂ) else 0)‖ ≤ _
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    split <;> simp
  have bound := (Matrix.l2_opNorm_mul C.M C.forward).trans (mul_le_mul proj
    (OwfCommit.MeasuredGateError.norm_gram _ (OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul C))
    (norm_nonneg _) zero_le_one)
  rw [one_mul] at bound
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [pow_two] using sq)).le.trans bound

/-- The bound for a common representation of two genuine success branches
has coefficient two, with no further norm premises. -/
theorem matchedGap_le {d w : ℕ} (C D : Circuit d) (K L : Fin w → Operator d)
    (repC : ∀ i j, privateAction (matchedKraus C) (Matrix.single i j 1) = privateAction K (Matrix.single i j 1))
    (repD : ∀ i j, privateAction (matchedKraus D) (Matrix.single i j 1) = privateAction L (Matrix.single i j 1)) :
    MatchedGap C D (2*‖columns K-columns L‖) := by
  intro r ρ T pos tr ht hc
  apply (matchedGap C D K L repC repD r ρ T pos tr ht hc).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [matched_contraction C K repC,matched_contraction D L repD]) (norm_nonneg _)

/-- A private column comparison suffices for the operational hypothesis of
the verifier theorem. All discarded reference registers can have arbitrary size. -/
theorem native_tested_gap {d w r : ℕ} (I : Instrument Bool d) (D : Circuit d)
    (K L : Fin w → Operator d)
    (repI : ∀ i j, privateAction (I.kraus true) (Matrix.single i j 1) = privateAction K (Matrix.single i j 1))
    (repD : ∀ i j, privateAction (matchedKraus D) (Matrix.single i j 1) = privateAction L (Matrix.single i j 1))
    (ρ T : Operator (d*r)) (pos : ρ.PosSemidef) (tr : ρ.trace = 1)
    (ht : T.PosSemidef) (hc : (1-T).PosSemidef) :
    |(T * jointToOperator (I.branch true (VerifiedSimulation.asDensity ρ pos tr).matrix)).trace.re -
      (T * D.matchedOutput ρ).trace.re| ≤ 2*‖columns K-columns L‖ := by
  let C := InstrumentDilation.circuit I
  have matchEq := InstrumentDilation.circuit_matchedOutput I (VerifiedSimulation.asDensity ρ pos tr).matrix
  rw [VerifiedSimulation.flatten_asDensity] at matchEq
  rw [← matchEq]
  apply matchedGap_le C D K L _ repD r ρ T pos tr ht hc
  intro i j
  rw [← repI]
  let σ : Operator d := Matrix.single i j 1
  have eq := InstrumentDilation.circuit_matchedOutput I (σ ⊗ₖ (1 : Operator 1))
  rw [matchedOutput_kraus,flattenedAction_joint] at eq
  have left := OwfCommit.KrausEquality.action_tensor (matchedKraus C) σ (1 : Operator 1)
  have right := OwfCommit.KrausEquality.action_tensor (I.kraus true) σ (1 : Operator 1)
  change referenceAction (matchedKraus C) (σ ⊗ₖ (1 : Operator 1)) =
    privateAction (matchedKraus C) σ ⊗ₖ (1 : Operator 1) at left
  change I.branch true (σ ⊗ₖ (1 : Operator 1)) = privateAction (I.kraus true) σ ⊗ₖ (1 : Operator 1) at right
  change jointToOperator (referenceAction (matchedKraus C) (σ ⊗ₖ (1 : Operator 1))) =
    jointToOperator (I.branch true (σ ⊗ₖ (1 : Operator 1))) at eq
  rw [left,right] at eq
  ext a b : 1
  have point := congrArg (fun M : Operator (d*1) => M (finProdFinEquiv (a,0)) (finProdFinEquiv (b,0))) eq
  simpa [jointToOperator,Matrix.kronecker_apply,σ] using point

end
end OwfCommit.MatchedKrausError
