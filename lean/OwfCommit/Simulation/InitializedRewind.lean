import OwfCommit.Simulation.PhysicalWorkspace
import OwfCommit.Circuits.Realization.MeasuredGateError

/-! The rewind is stable under perturbing the initialized columns alone.
The two unitaries can act arbitrarily differently on nonblank inputs. -/
namespace OwfCommit.InitializedRewind
open Matrix RewindCircuit SimulatorCost GuessCircuitCost
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

abbrev inLayout {d : ℕ} (L : Layout d) (U : unitaryGroup (Fin (d*L.workspace)) ℂ) : Circuit d :=
  ⟨L.workspace,L.zero,U,L.matchFlag,L.finish⟩

open private OwfCommit.RewindCircuit.Circuit.rewind_matrix OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul
  OwfCommit.RewindCircuit.clm_phase OwfCommit.RewindCircuit.clm_projective
  OwfCommit.RewindCircuit.projector_selfadjoint OwfCommit.RewindCircuit.projector_mul_self from OwfCommit.Simulation.RewindCircuit
open private OwfCommit.MeasuredGateError.norm_gram from OwfCommit.Circuits.Realization.MeasuredGateError

private def phase {m : ℕ} (Q : Operator m) : Operator m := 1 + (Complex.I-1) • Q

private theorem phase_bound {m} (Q : Operator m) (adj : Qᴴ = Q) (idem : Q*Q = Q) : ‖phase Q‖ ≤ 1 := by
  change ‖clm (1+(Complex.I-1) • Q)‖ ≤ 1
  rw [OwfCommit.RewindCircuit.clm_phase]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [QuantumRewinding.phase_norm _ (OwfCommit.RewindCircuit.clm_projective Q adj idem),one_mul]

private theorem range_bound {d m} (A : Rect d m) (gram : Aᴴ*A = 1) : ‖phase (A*Aᴴ)‖ ≤ 1 := by
  apply phase_bound
  · simp
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ A,gram,Matrix.one_mul]

private theorem times {d e f} (A : Rect e f) (B : Rect d e) (a b : ℝ) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b := (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

theorem range_gap {d m} (A B : Rect d m) (hA : Aᴴ*A = 1) (hB : Bᴴ*B = 1) :
    ‖phase (A*Aᴴ) - phase (B*Bᴴ)‖ ≤ 4*‖A-B‖ := by
  have a := OwfCommit.MeasuredGateError.norm_gram A hA
  have b := OwfCommit.MeasuredGateError.norm_gram B hB
  have skew : ‖Aᴴ-Bᴴ‖ = ‖A-B‖ := by rw [← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose]
  have expr : A*Aᴴ - B*Bᴴ = (A-B)*Aᴴ + B*(Aᴴ-Bᴴ) := by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel
  have delta : ‖A*Aᴴ-B*Bᴴ‖ ≤ ‖A-B‖+‖A-B‖ := by
    rw [expr]
    apply (norm_add_le ..).trans
    apply add_le_add
    · simpa only [mul_one] using times (A-B) Aᴴ _ 1 le_rfl (by simpa only [Matrix.l2_opNorm_conjTranspose] using a)
    · simpa only [one_mul] using times B (Aᴴ-Bᴴ) 1 _ b skew.le
  have scal : ‖(Complex.I-1)‖ ≤ 2 := (norm_sub_le ..).trans (by simp; norm_num)
  unfold phase
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul]
  exact (mul_le_mul scal delta (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem columns_gap {d : ℕ} (L : Layout d) (U V : unitaryGroup (Fin (d*L.workspace)) ℂ) :
    ‖(inLayout L U).rewind - (inLayout L V).rewind‖ ≤
      5 * ‖(inLayout L U).forward - (inLayout L V).forward‖ := by
  let A := (inLayout L U).forward
  let B := (inLayout L V).forward
  let M := phase (inLayout L U).M
  let X := phase (A*Aᴴ)
  let Y := phase (B*Bᴴ)
  have a := OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul (inLayout L U)
  have b := OwfCommit.RewindCircuit.Circuit.forward_adjoint_mul (inLayout L V)
  have mb : ‖M‖ ≤ 1 := phase_bound _ (OwfCommit.RewindCircuit.projector_selfadjoint _) (OwfCommit.RewindCircuit.projector_mul_self _)
  have xb : ‖X‖ ≤ 1 := range_bound _ a
  have db : ‖X-Y‖ ≤ 4*‖A-B‖ := range_gap _ _ a b
  have mbb : ‖M*B‖ ≤ 1 := by simpa only [mul_one] using times M B 1 1 mb (OwfCommit.MeasuredGateError.norm_gram _ b)
  have xm : ‖X*M‖ ≤ 1 := by simpa only [mul_one] using times X M 1 1 xb mb
  have expr : (X*M)*A - (Y*M)*B = (X*M)*(A-B) + (X-Y)*(M*B) := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc]; abel
  rw [OwfCommit.RewindCircuit.Circuit.rewind_matrix,OwfCommit.RewindCircuit.Circuit.rewind_matrix]
  change ‖(X*M)*A - (Y*M)*B‖ ≤ 5*‖A-B‖
  rw [expr]
  have t1 := times (X*M) (A-B) 1 _ xm le_rfl
  have t2 := times (X-Y) (M*B) _ 1 db mbb
  exact (norm_add_le ..).trans ((add_le_add t1 t2).trans_eq (by ring))

open ClassicalInteraction OutputChannel RepeatedChannels
open scoped ComplexOrder InnerProductSpace
open private OwfCommit.PaddedSimulatorRound.test_eq OwfCommit.PaddedSimulatorRound.effect_contract
  from OwfCommit.Simulation.PaddedSimulatorRound
open private OwfCommit.SZKApproximateRound.finishInstrument OwfCommit.SZKApproximateRound.norm_isometry
  OwfCommit.SZKApproximateRound.clm_sub OwfCommit.SZKApproximateRound.extend_sub from OwfCommit.Simulation.Implementation.ApproximateRound
open private OwfCommit.RewindCircuit.Circuit.rewind_adjoint_mul from OwfCommit.Simulation.RewindCircuit

theorem effect_gap {d : ℕ} (L : Layout d) (U V : unitaryGroup (Fin (d*L.workspace)) ℂ) :
    SZKApproximateRepeats.RoundGap (inLayout L U).instrument (inLayout L V).instrument
      (10 * ‖(inLayout L U).forward - (inLayout L V).forward‖) := by
  intro r ρ T hρ trace ht hc
  let X := (inLayout L U).rewind
  let Y := (inLayout L V).rewind
  let σ := purify ρ hρ
  let x := clm (extend (d*r) (extend r X)) σ
  let y := clm (extend (d*r) (extend r Y)) σ
  have gx := OwfCommit.RewindCircuit.Circuit.rewind_adjoint_mul (inLayout L U)
  have gy := OwfCommit.RewindCircuit.Circuit.rewind_adjoint_mul (inLayout L V)
  have one : ‖σ‖ = 1 := purify_norm _ _ trace
  have hx : ‖x‖ = 1 := (OwfCommit.SZKApproximateRound.norm_isometry X gx r (d*r) σ).trans one
  have hy : ‖y‖ = 1 := (OwfCommit.SZKApproximateRound.norm_isometry Y gy r (d*r) σ).trans one
  have dist : ‖x-y‖ ≤ ‖X-Y‖ := by
    dsimp only [x,y]
    rw [← _root_.sub_apply,← OwfCommit.SZKApproximateRound.clm_sub,
      ← OwfCommit.SZKApproximateRound.extend_sub,← OwfCommit.SZKApproximateRound.extend_sub]
    have v := (clm (extend (d*r) (extend r (X-Y)))).le_opNorm σ
    rw [one,mul_one] at v
    exact v.trans ((SZKApproximateWord.norm_clm_extend_le ..).trans (SZKApproximateWord.norm_clm_extend_le r _))
  change |(T * (liftPrivate (ofInstrument (OwfCommit.SZKApproximateRound.finishInstrument L.finish X gx)) r).apply ρ).trace.re -
    (T * (liftPrivate (ofInstrument (OwfCommit.SZKApproximateRound.finishInstrument L.finish Y gy)) r).apply ρ).trace.re| ≤ _
  rw [OwfCommit.PaddedSimulatorRound.test_eq _ X gx _ _ hρ,OwfCommit.PaddedSimulatorRound.test_eq _ Y gy _ _ hρ]
  have tested := QuantumRewinding.abs_expectation_sub_le _ (OwfCommit.PaddedSimulatorRound.effect_contract L.finish (d*r) T ht hc) x y
  rw [hx,hy,one_add_one_eq_two] at tested
  exact tested.trans ((mul_le_mul_of_nonneg_left (dist.trans (columns_gap L U V)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end
end OwfCommit.InitializedRewind
