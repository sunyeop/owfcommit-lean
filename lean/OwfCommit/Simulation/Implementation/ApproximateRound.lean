import OwfCommit.Simulation.Implementation.PhysicalForward
import OwfCommit.Simulation.SampledHonest

/-! Execute a synthesized rewind word on the ideal input register and keep the
same native finish channel. The comparison includes arbitrary references. -/
namespace OwfCommit.SZKApproximateRound

open ClassicalInteraction Matrix OutputChannel RepeatedChannels RewindCircuit
open scoped Classical ComplexOrder InnerProductSpace Matrix.Norms.L2Operator
noncomputable section

open private OwfCommit.RewindCircuit.initialize_adjoint_mul OwfCommit.RewindCircuit.extend_def
  OwfCommit.RewindCircuit.clm_add OwfCommit.RewindCircuit.vectorize OwfCommit.RewindCircuit.trace_vectorized
  OwfCommit.RewindCircuit.liftChannel OwfCommit.RewindCircuit.Circuit.finalReference from OwfCommit.Simulation.RewindCircuit

private theorem extend_sub {d e : ℕ} (r : ℕ) (U V : Rect d e) :
    extend r (U - V) = extend r U - extend r V := by
  rw [OwfCommit.RewindCircuit.extend_def, map_sub,
    ← OwfCommit.RewindCircuit.extend_def, ← OwfCommit.RewindCircuit.extend_def]

private theorem clm_sub {d e : ℕ} (U V : Rect d e) : clm (U - V) = clm U - clm V := by
  apply eq_sub_of_add_eq
  rw [← OwfCommit.RewindCircuit.clm_add, sub_add_cancel]

private def finishInstrument {d e : ℕ} (finish : Channel e d) (F : Rect d e)
    (isometry : Fᴴ * F = 1) : Instrument Unit d where
  rank _ := finish.rank
  kraus _ j := finish.kraus j * F
  complete := by
    simp only [Fintype.sum_unique, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc (finish.kraus _)ᴴ, ← Matrix.sum_mul]
    rw [finish.complete, Matrix.one_mul, isometry]

private theorem finish_apply {d e : ℕ} (finish : Channel e d) (F : Rect d e)
    (isometry : Fᴴ * F = 1) (r : ℕ) (ρ : Operator (d*r)) :
    (liftPrivate (ofInstrument (finishInstrument finish F isometry)) r).apply ρ =
      (OwfCommit.RewindCircuit.liftChannel r finish).apply (extend r F * ρ * (extend r F)ᴴ) := by
  change (∑ j, extend r (finish.kraus j * F) * ρ * (extend r (finish.kraus j * F))ᴴ) = _
  simp only [OwfCommit.RewindCircuit.liftChannel, Channel.apply, extend_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]
  rfl

section Round

variable {d : ℕ} (C : Circuit d)

def initialized {H : SimulatorCost.GateSet} (word : List (SimulatorCost.Step H (d*C.workspace))) :
    Rect d (d*C.workspace) := SimulatorCost.run word * C.Z

private theorem Z_gram : C.Zᴴ * C.Z = 1 := OwfCommit.RewindCircuit.initialize_adjoint_mul d C.zero

theorem initialized_gram {H : SimulatorCost.GateSet} (word : List (SimulatorCost.Step H (d*C.workspace))) :
    (initialized C word)ᴴ * initialized C word = 1 := by
  let U : unitaryGroup (Fin (d*C.workspace)) ℂ :=
    ⟨SimulatorCost.run word, Matrix.mem_unitaryGroup_iff.mpr (SimulatorCost.run_unitary _)⟩
  change (U.val * C.Z)ᴴ * (U.val * C.Z) = (1 : Operator d)
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ * U.val = 1 from Unitary.coe_star_mul_self U,
    Matrix.one_mul, Z_gram]

/-- Initialize, execute the emitted unitary word and apply the actual answer,
abort and fallback channel. The finish channel is shared with the ideal round. -/
def instrument {H : SimulatorCost.GateSet} (word : List (SimulatorCost.Step H (d*C.workspace))) :
    Instrument Unit d := finishInstrument C.finish (initialized C word) (initialized_gram C word)

theorem instrument_ideal {G : SimulatorCost.GateSet} (code : SimulatorCost.Code G C) :
    instrument C code.word = C.instrument := by
  unfold instrument initialized finishInstrument Circuit.instrument
  simp only [code.denotes]

private theorem norm_isometry {a b : ℕ} (F : Rect a b) (hF : Fᴴ * F = 1) (r p : ℕ)
    (x : OpeningSpace ((a*r)*p)) : ‖clm (extend p (extend r F)) x‖ = ‖x‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr ?_ x
  rw [← clm_adjoint, ← clm_mul, ← extend_adjoint, ← extend_adjoint,
    ← extend_mul, ← extend_mul, hF, extend_one, extend_one, clm_one]

private theorem effect_born {G : SimulatorCost.GateSet} (word : List (SimulatorCost.Step G (d*C.workspace)))
    {r : ℕ} (ρ T : Operator (d*r)) (hρ : ρ.PosSemidef) :
    let F := initialized C word
    let x := clm (extend (d*r) (extend r F)) (purify ρ hρ)
    (T * (liftPrivate (ofInstrument (instrument C word)) r).apply ρ).trace.re =
      (⟪x, C.effect (d*r) T x⟫_ℂ).re := by
  dsimp only
  rw [instrument, finish_apply, Channel.trace_dual, Circuit.effect, purify,
    OwfCommit.RewindCircuit.trace_vectorized, sqrt_factor ρ hρ]
  rfl

/-- The output comparison tests arbitrary effects on the verifier and reference.
Its input bound is on the synthesized unitary before the tested readout. -/
theorem effect_gap {G H : SimulatorCost.GateSet} (ideal : SimulatorCost.Code G C)
    (actual : List (SimulatorCost.Step H (d*C.workspace))) {ε : ℝ}
    (unitaryError : ∀ r p, ‖clm (extend p (extend r (SimulatorCost.run ideal.word -
      SimulatorCost.run actual)))‖ ≤ ε)
    (r : ℕ) (ρ T : Operator (d*r)) (hρ : ρ.PosSemidef) (tr : ρ.trace = 1)
    (hT : T.PosSemidef) (hcomp : (1-T).PosSemidef) :
    |(T * (liftPrivate (ofInstrument C.instrument) r).apply ρ).trace.re -
      (T * (liftPrivate (ofInstrument (instrument C actual)) r).apply ρ).trace.re| ≤ 2 * ε := by
  let p := d*r
  let z := purify ρ hρ
  let x := clm (extend p (extend r (initialized C ideal.word))) z
  let y := clm (extend p (extend r (initialized C actual))) z
  let e := C.effect p T
  have hz : ‖z‖ = 1 := purify_norm ρ hρ tr
  have hx : ‖x‖ = 1 := (norm_isometry _ (initialized_gram C ideal.word) r p z).trans hz
  have hy : ‖y‖ = 1 := (norm_isometry _ (initialized_gram C actual) r p z).trans hz
  have hin := norm_isometry C.Z (Z_gram C) r p z
  have distance : ‖x - y‖ ≤ ε := by
    let v := clm (extend p (extend r C.Z)) z
    change ‖clm (extend p (extend r (SimulatorCost.run ideal.word * C.Z))) z -
      clm (extend p (extend r (SimulatorCost.run actual * C.Z))) z‖ ≤ _
    simp only [extend_mul, clm_mul, ContinuousLinearMap.comp_apply]
    rw [← _root_.sub_apply, ← clm_sub, ← extend_sub, ← extend_sub]
    change ‖clm (extend p (extend r (SimulatorCost.run ideal.word - SimulatorCost.run actual))) v‖ ≤ ε
    have h := (clm (extend p (extend r (SimulatorCost.run ideal.word - SimulatorCost.run actual)))).le_opNorm v
    change ‖v‖ = ‖z‖ at hin
    rw [hin, hz, mul_one] at h
    exact h.trans (unitaryError r p)
  rw [← instrument_ideal C ideal, effect_born C ideal.word ρ T hρ, effect_born C actual ρ T hρ]
  change |(⟪x,e x⟫_ℂ).re - (⟪y,e y⟫_ℂ).re| ≤ _
  calc
    _ ≤ (‖x‖ + ‖y‖) * ‖x-y‖ := QuantumRewinding.abs_expectation_sub_le e (C.effect_contract p T hT hcomp) x y
    _ ≤ _ := by rw [hx, hy, one_add_one_eq_two]; exact mul_le_mul_of_nonneg_left distance (by norm_num)

end Round
end
end OwfCommit.SZKApproximateRound
