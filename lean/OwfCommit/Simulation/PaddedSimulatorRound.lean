import OwfCommit.Simulation.Implementation.ApproximateRound
import OwfCommit.Simulation.Implementation.ApproximateWord
import OwfCommit.Simulation.Implementation.ApproximateRepeats

/-! A physical qubit round may leak outside its logical workspace. Its
decoder compresses the logical branch and resets the orthogonal branch
before applying the original finish channel. -/
namespace OwfCommit.PaddedSimulatorRound

open ClassicalInteraction Matrix OutputChannel RepeatedChannels RewindCircuit SimulatorCost
open scoped Classical ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open private OwfCommit.RewindCircuit.initialize_adjoint_mul OwfCommit.RewindCircuit.extend_pos OwfCommit.RewindCircuit.extend_def
  OwfCommit.RewindCircuit.trace_vectorized OwfCommit.RewindCircuit.liftChannel
  OwfCommit.RewindCircuit.Circuit.rewind_adjoint_mul OwfCommit.RewindCircuit.reset from OwfCommit.Simulation.RewindCircuit
open private OwfCommit.SZKApproximateRound.finishInstrument OwfCommit.SZKApproximateRound.finish_apply
  OwfCommit.SZKApproximateRound.norm_isometry OwfCommit.SZKApproximateRound.clm_sub
  OwfCommit.SZKApproximateRound.extend_sub from OwfCommit.Simulation.Implementation.ApproximateRound

section Decode

variable {a b c : ℕ} (E : Rect a b) (hE : Eᴴ * E = 1) (fallback : Fin a)

def slack : Operator b := 1 - E * Eᴴ

include hE in
theorem slack_mul : slack E * E = 0 := by
  rw [slack, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]

private theorem slack_adjoint : (slack E)ᴴ = slack E := by
  simp [slack]

include hE in
private theorem slack_gram : (slack E)ᴴ * slack E = slack E := by
  have pe : E * Eᴴ * (E * Eᴴ) = E * Eᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul]
  rw [slack_adjoint, slack, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, pe, sub_self, sub_zero]

private def decoderKraus : Option (Fin b) → Rect b a
  | none => Eᴴ
  | some i => (OwfCommit.RewindCircuit.reset b fallback).kraus i * slack E

private def labels (b : ℕ) : Fin (b + 1) ≃ Option (Fin b) := finSuccEquiv' (Fin.last b)

include hE in
/-- The first Kraus operator compresses the code. The other operators
measure the complement and output the designated logical basis state. -/
def decoder : Channel b a where
  rank := b + 1
  kraus i := decoderKraus E fallback (labels b i)
  complete := by
    rw [(labels b).sum_comp (fun i => (decoderKraus E fallback i)ᴴ * decoderKraus E fallback i),
      Fintype.sum_option]
    simp only [decoderKraus, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc ((OwfCommit.RewindCircuit.reset b fallback).kraus _)ᴴ, ← Matrix.sum_mul]
    have complete : (∑ i : Fin b, ((OwfCommit.RewindCircuit.reset b fallback).kraus i)ᴴ *
        (OwfCommit.RewindCircuit.reset b fallback).kraus i) = 1 :=
      (OwfCommit.RewindCircuit.reset b fallback).complete
    rw [complete, Matrix.one_mul, slack_gram E hE, slack]
    abel

theorem decoder_embedded (r : ℕ) (ρ : Operator (a*r)) :
    (OwfCommit.RewindCircuit.liftChannel r (decoder E hE fallback)).apply
      (extend r E * ρ * (extend r E)ᴴ) = ρ := by
  change (∑ i, extend r (decoderKraus E fallback (labels b i)) *
    (extend r E * ρ * (extend r E)ᴴ) * (extend r (decoderKraus E fallback (labels b i)))ᴴ) = ρ
  rw [(labels b).sum_comp (fun i => extend r (decoderKraus E fallback i) *
    (extend r E * ρ * (extend r E)ᴴ) * (extend r (decoderKraus E fallback i))ᴴ), Fintype.sum_option]
  have factor (K : Rect b a) : extend r K * (extend r E * ρ * (extend r E)ᴴ) * (extend r K)ᴴ =
      extend r (K * E) * ρ * (extend r (K * E))ᴴ := by
    simp only [extend_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [factor]
  have zero : extend r (0 : Operator a) = 0 := by rw [OwfCommit.RewindCircuit.extend_def, map_zero]
  simp [decoderKraus, hE, Matrix.mul_assoc, slack_mul E hE, extend_one, zero]

def compose (A : Channel a b) (B : Channel b c) : Channel a c where
  rank := A.rank * B.rank
  kraus i := B.kraus (finProdFinEquiv.symm i).2 * A.kraus (finProdFinEquiv.symm i).1
  complete := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
    calc
      _ = ∑ i, (A.kraus i)ᴴ * (∑ j, (B.kraus j)ᴴ * B.kraus j) * A.kraus i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Matrix.mul_sum, Matrix.sum_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by simp [B.complete, A.complete]

theorem lift_compose_apply (A : Channel a b) (B : Channel b c) (r : ℕ) (ρ : Operator (a*r)) :
    (OwfCommit.RewindCircuit.liftChannel r (compose A B)).apply ρ =
      (OwfCommit.RewindCircuit.liftChannel r B).apply ((OwfCommit.RewindCircuit.liftChannel r A).apply ρ) := by
  change (∑ i : Fin (A.rank * B.rank), extend r (B.kraus (finProdFinEquiv.symm i).2 *
    A.kraus (finProdFinEquiv.symm i).1) * ρ *
    (extend r (B.kraus (finProdFinEquiv.symm i).2 * A.kraus (finProdFinEquiv.symm i).1))ᴴ) =
    ∑ j, extend r (B.kraus j) * (∑ i, extend r (A.kraus i) * ρ * (extend r (A.kraus i))ᴴ) *
      (extend r (B.kraus j))ᴴ
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Equiv.symm_apply_apply, extend_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Decode

section Comparison

variable {d p : ℕ} (C : Circuit d) (E : Rect (d*C.workspace) p) (hE : Eᴴ * E = 1)

def initialized (U : unitaryGroup (Fin p) ℂ) : Rect d p := (U.val * E) * C.Z

include hE in
private theorem initialized_gram (U : unitaryGroup (Fin p) ℂ) :
    (initialized C E U)ᴴ * initialized C E U = 1 := by
  have unit : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  simp only [initialized, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.valᴴ U.val, unit, Matrix.one_mul, ← Matrix.mul_assoc Eᴴ E,
    hE, Matrix.one_mul, Circuit.Z, OwfCommit.RewindCircuit.initialize_adjoint_mul]

include hE in
private theorem embedded_gram : (E * C.rewind)ᴴ * (E * C.rewind) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ E, hE, Matrix.one_mul,
    OwfCommit.RewindCircuit.Circuit.rewind_adjoint_mul]

def physicalFinish (hd : 0 < d) : Channel p d :=
  compose (decoder E hE (finProdFinEquiv (⟨0,hd⟩,C.zero))) C.finish

def instrumentUnitary (U : unitaryGroup (Fin p) ℂ) : Instrument Unit d :=
  if hd : 0 < d then
    OwfCommit.SZKApproximateRound.finishInstrument (physicalFinish C E hE hd) (initialized C E U)
      (initialized_gram C E hE U)
  else SequentialVerifier.identity d

private theorem embedded_finish (hd : 0 < d) (r : ℕ) (ρ : Operator (d*r)) :
    (liftPrivate (ofInstrument (OwfCommit.SZKApproximateRound.finishInstrument
      (physicalFinish C E hE hd) (E * C.rewind) (embedded_gram C E hE))) r).apply ρ =
      (liftPrivate (ofInstrument C.instrument) r).apply ρ := by
  change _ = (liftPrivate (ofInstrument (OwfCommit.SZKApproximateRound.finishInstrument
    C.finish C.rewind (OwfCommit.RewindCircuit.Circuit.rewind_adjoint_mul C))) r).apply ρ
  rw [OwfCommit.SZKApproximateRound.finish_apply, OwfCommit.SZKApproximateRound.finish_apply,
    physicalFinish, lift_compose_apply, ← decoder_embedded E hE (finProdFinEquiv (⟨0,hd⟩,C.zero)) r
      (extend r C.rewind * ρ * (extend r C.rewind)ᴴ)]
  simp only [extend_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private def effect (F : Channel p d) {r : ℕ} (s : ℕ) (T : Operator (d*r)) :
    OpeningSpace ((p*r)*s) →L[ℂ] OpeningSpace ((p*r)*s) :=
  clm (extend s ((OwfCommit.RewindCircuit.liftChannel r F).pullback T))

private theorem effect_contract (F : Channel p d) {r : ℕ} (s : ℕ) (T : Operator (d*r))
    (hT : T.PosSemidef) (hc : (1 - T).PosSemidef) : ‖effect F s T‖ ≤ 1 := by
  let V := OwfCommit.RewindCircuit.liftChannel r F
  change ‖extend s (V.pullback T)‖ ≤ 1
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ (OwfCommit.RewindCircuit.extend_pos (V.pullback_pos hT)).nonneg).mpr ?_
  apply sub_nonneg.mp
  have eq : extend s (1 - V.pullback T) = 1 - extend s (V.pullback T) := by
    rw [OwfCommit.SZKApproximateRound.extend_sub, extend_one]
  rw [← eq]
  exact (OwfCommit.RewindCircuit.extend_pos (V.pullback_complement_pos hc)).nonneg

private theorem test_eq (F : Channel p d) (J : Rect d p) (hj : Jᴴ * J = 1) {r : ℕ}
    (ρ T : Operator (d*r)) (hρ : ρ.PosSemidef) :
    let x := clm (extend (d*r) (extend r J)) (purify ρ hρ)
    (T * (liftPrivate (ofInstrument (OwfCommit.SZKApproximateRound.finishInstrument F J hj)) r).apply ρ).trace.re =
      (⟪x, effect F (d*r) T x⟫_ℂ).re := by
  dsimp only
  rw [OwfCommit.SZKApproximateRound.finish_apply, Channel.trace_dual, effect, purify,
    OwfCommit.RewindCircuit.trace_vectorized, sqrt_factor ρ hρ]

theorem effect_gap_unitary (U : unitaryGroup (Fin p) ℂ) {ε : ℝ}
    (error : ‖clm (E * C.rewind - initialized C E U)‖ ≤ ε) :
    SZKApproximateRepeats.RoundGap C.instrument (instrumentUnitary C E hE U) (2*ε) := by
  intro r ρ T hρ trace hT hc
  by_cases hd : 0 < d
  · let F := physicalFinish C E hE hd
    let X := E * C.rewind
    let Y := initialized C E U
    let z := purify ρ hρ
    let x := clm (extend (d*r) (extend r X)) z
    let y := clm (extend (d*r) (extend r Y)) z
    have hz : ‖z‖ = 1 := purify_norm ρ hρ trace
    have hx : ‖x‖ = 1 := (OwfCommit.SZKApproximateRound.norm_isometry X (embedded_gram C E hE) r (d*r) z).trans hz
    have hy : ‖y‖ = 1 := (OwfCommit.SZKApproximateRound.norm_isometry Y (initialized_gram C E hE U) r (d*r) z).trans hz
    have dist : ‖x-y‖ ≤ ε := by
      dsimp only [x,y]
      rw [← _root_.sub_apply, ← OwfCommit.SZKApproximateRound.clm_sub,
        ← OwfCommit.SZKApproximateRound.extend_sub, ← OwfCommit.SZKApproximateRound.extend_sub]
      have h := (clm (extend (d*r) (extend r (X-Y)))).le_opNorm z
      rw [hz, mul_one] at h
      exact h.trans ((SZKApproximateWord.norm_clm_extend_le (d*r) _).trans
        ((SZKApproximateWord.norm_clm_extend_le r _).trans error))
    rw [instrumentUnitary, dite_eq_left hd, ← embedded_finish C E hE hd r ρ,
      test_eq, test_eq]
    change |(⟪x,effect F (d*r) T x⟫_ℂ).re - (⟪y,effect F (d*r) T y⟫_ℂ).re| ≤ 2*ε
    have h := QuantumRewinding.abs_expectation_sub_le _ (effect_contract F (d*r) T hT hc) x y
    rw [hx, hy, one_add_one_eq_two] at h
    exact h.trans (mul_le_mul_of_nonneg_left dist (by norm_num))
  · have zero : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    simp [Matrix.trace] at trace

end Comparison

section Word

variable {d q : ℕ} (C : Circuit d) (E : Rect (d*C.workspace) (2^q)) (hE : Eᴴ * E = 1)
  {G : GateSet} (word : List (Step G (2^q)))

def wordUnitary : unitaryGroup (Fin (2^q)) ℂ := ⟨run word, Matrix.mem_unitaryGroup_iff.mpr (run_unitary word)⟩

def instrument : Instrument Unit d := instrumentUnitary C E hE (wordUnitary word)

theorem effect_gap {ε : ℝ} (error : ‖clm (E * C.rewind - (run word * E) * C.Z)‖ ≤ ε) :
    SZKApproximateRepeats.RoundGap C.instrument (instrument C E hE word) (2*ε) :=
  effect_gap_unitary C E hE (wordUnitary word) error

theorem effect_gap_word {G₀ : GateSet} (ideal : Code G₀ C) {ε : ℝ}
    (error : ‖clm (run word * E - E * run ideal.word)‖ ≤ ε) :
    SZKApproximateRepeats.RoundGap C.instrument (instrument C E hE word) (2*ε) := by
  apply effect_gap C E hE word
  rw [← ideal.denotes, ← Matrix.mul_assoc, ← Matrix.sub_mul, clm_mul]
  have z : ‖clm C.Z‖ ≤ 1 :=
    (clm C.Z).opNorm_le_bound (by norm_num) fun x => by
      rw [one_mul]
      exact ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr (by
        rw [← clm_adjoint, ← clm_mul, Circuit.Z, OwfCommit.RewindCircuit.initialize_adjoint_mul, clm_one]) x).le
  have he : ‖clm (E * run ideal.word - run word * E)‖ ≤ ε := by
    rw [OwfCommit.SZKApproximateRound.clm_sub, norm_sub_rev, ← OwfCommit.SZKApproximateRound.clm_sub]
    exact error
  have h := ContinuousLinearMap.opNorm_comp_le (clm (E * run ideal.word - run word * E)) (clm C.Z)
  exact h.trans ((mul_le_mul_of_nonneg_left z (norm_nonneg _)).trans (by simpa only [mul_one] using he))

end Word

end
end OwfCommit.PaddedSimulatorRound
