import V19GuessEffect

/-! The initialized projective test for value estimation of the actual
native guess. The projected score includes arbitrary untouched references. -/
namespace OwfCommit.V19NativeGuessRepair

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments CompilerTarget
open V19PublicKey TwoPhaseCommitment InstrumentDilation
open scoped Classical ComplexOrder MatrixOrder Kronecker

noncomputable section

private theorem readEffect_sqrt {s : ℕ} (E : Operator s) (h : E.PosSemidef) (hc : (1-E).PosSemidef) :
    readEffect (OpeningHybrid.instrument E h hc) true = E := by
  change (∑ _ : Fin 1, (CFC.sqrt E)ᴴ * CFC.sqrt E) = E
  have hermitian : (CFC.sqrt E)ᴴ = CFC.sqrt E := (CFC.sqrt_nonneg E).posSemidef.1
  simp only [Finset.univ_unique,Finset.sum_singleton,hermitian]
  rw [← sq, CFC.sq_sqrt E h.nonneg]

private theorem extend_sq {s r : ℕ} (K : Operator s) :
    (extendReference s r K)ᴴ * extendReference s r K = extendReference s r (Kᴴ * K) := by
  change (K ⊗ₖ (1 : Operator r))ᴴ * (K ⊗ₖ (1 : Operator r)) = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul]
  rfl

/-- Every subnormalized recorder prefix uses the same effect, acting as the
identity on the protected reference. -/
theorem instrument_score {s r : ℕ} (J : Instrument Bool s) (ρ : JointOperator s r) :
    RecorderRepairCost.success J ρ = ((extendReference s r (readEffect J true)) * ρ).trace.re := by
  unfold RecorderRepairCost.success Instrument.branch readEffect
  rw [Matrix.trace_sum, map_sum, Matrix.sum_mul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_cycle,extend_sq]

section Test

private def amplitude (i : Fin 3) : ℂ := ((if i = 2 then Real.sqrt (1/2) else 1/2) : ℝ)

private def flagVector : Matrix (Fin 3) (Fin 1) ℂ := fun i _ => amplitude i

private def flagProjector (i : Fin 3) : Operator 3 := Matrix.diagonal (fun j => if j = i then 1 else 0)

private theorem amplitude_sq (i : Fin 3) : star (amplitude i) * amplitude i =
    if i = 2 then (1/2 : ℂ) else 1/4 := by
  by_cases bit : i = 2
  · simp only [amplitude,bit,ite_true,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul]
    rw [← sq,Real.sq_sqrt (by norm_num)]
    norm_num
  · simp [amplitude,bit]
    norm_num

private theorem flagVector_iso : flagVectorᴴ * flagVector = 1 := by
  ext a b : 1
  have equal : a = b := Subsingleton.elim _ _
  rw [equal,Matrix.one_apply_eq]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,flagVector,amplitude_sq,Fin.sum_univ_three]
  norm_num

private theorem flag_compression (i : Fin 3) :
    flagVectorᴴ * flagProjector i * flagVector = (if i = 2 then (1/2 : ℂ) else 1/4) • (1 : Operator 1) := by
  ext a b : 1
  have equal : a = b := Subsingleton.elim _ _
  rw [flagProjector,Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Matrix.conjTranspose_apply,flagVector,mul_ite,ite_mul,equal]
  change star (amplitude i) * amplitude i = _
  simpa only [one_div] using amplitude_sq i

private theorem flag_hermitian (i : Fin 3) : (flagProjector i)ᴴ = flagProjector i := by
  simp [flagProjector]

private theorem flag_mul (i j : Fin 3) : flagProjector i * flagProjector j =
    if i = j then flagProjector i else 0 := by
  classical
  rw [flagProjector,flagProjector,Matrix.diagonal_mul_diagonal]
  by_cases same : i = j
  · subst j
    simp only [ite_true]
    congr 1
    funext k
    by_cases self : k = i <;> simp [self]
  · rw [ite_eq_right same,← Matrix.diagonal_zero]
    congr 1
    funext k
    by_cases left : k = i
    · simp [left,same]
    · simp [left]

variable {s : ℕ} (G : V19PhysicalReadout.Dilation s)

abbrev Flagged (e : ℕ) := Fin 3 × Fin e
abbrev Padded (s : ℕ) := Fin 1 × Fin s

/-- The auxiliary flag starts in the amplitudes (1/2, 1/2, 1/√2) and
the guess workspace starts blank. -/
def init : Matrix (Flagged (s*G.workspace)) (Padded s) ℂ := flagVector ⊗ₖ G.init

def projectA : Matrix (Flagged (s*G.workspace)) (Flagged (s*G.workspace)) ℂ :=
  flagProjector 0 ⊗ₖ (1 : Operator (s*G.workspace)) + flagProjector 2 ⊗ₖ G.accept

def projectB : Matrix (Flagged (s*G.workspace)) (Flagged (s*G.workspace)) ℂ := init G * (init G)ᴴ

theorem init_iso : (init G)ᴴ * init G = 1 := by
  rw [init,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,flagVector_iso,G.init_iso,
    Matrix.one_kronecker_one]

theorem projectA_adjoint : (projectA G)ᴴ = projectA G := by
  simp [projectA,Matrix.conjTranspose_kronecker,flag_hermitian,G.hermitian]

theorem projectA_squared : projectA G * projectA G = projectA G := by
  simp [projectA,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_kronecker_mul,flag_mul,G.projective]

theorem projectB_adjoint : (projectB G)ᴴ = projectB G := by
  simp [projectB,Matrix.conjTranspose_mul]

theorem projectB_squared : projectB G * projectB G = projectB G := by
  rw [projectB,Matrix.mul_assoc,← Matrix.mul_assoc (init G)ᴴ,init_iso,Matrix.one_mul]

/-- The initial compression of the two-projector test used for CMSZ value
estimation, before the linear rescaling of the equal-outcome statistics. -/
theorem test_compression : (init G)ᴴ * projectA G * init G =
    ((1/4 : ℂ) • (1 : Operator 1)) ⊗ₖ (1 : Operator s) +
      ((1/2 : ℂ) • (1 : Operator 1)) ⊗ₖ (G.initᴴ * G.accept * G.init) := by
  simp only [init,projectA,Matrix.conjTranspose_kronecker,Matrix.mul_add,Matrix.add_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,G.init_iso,flag_compression]
  norm_num

end Test

section Concrete

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ) (R : PublicStop.Rule) (negate : Bool)
private abbrev A := V19Grid.schedule I.wire f
variable (normal : (A I f).normal n = true) (component : Fin ((A I f).componentsPred n+1))
  (i : Fin ((A I f).copies.count n)) (t : Transcript) (mask : Message) (c : C.Control)

private abbrev effect := V19GuessEffect.binaryEffect I f n R negate normal component i t mask c
private abbrev measure := V19GuessEffect.guessingInstrument I f n R negate normal component i t mask c

theorem native_score {r : ℕ} (ρ : JointOperator C.memory r) :
    RecorderRepairCost.success (measure I f n R negate normal component i t mask c) ρ =
      ((extendReference C.memory r (effect I f n R negate normal component i t mask c)) * ρ).trace.re := by
  rw [instrument_score]
  simp only [measure, V19GuessEffect.guessingInstrument, readEffect_sqrt]

/-- Finite reversible dilation of the native guessing test. -/
def nativeDilation : V19PhysicalReadout.Dilation C.memory :=
  let J := measure I f n R negate normal component i t mask c
  V19InstrumentReflection.gates J (unitary J) true

theorem native_compression :
    let G := nativeDilation I f n R negate normal component i t mask c
    G.initᴴ * G.accept * G.init = effect I f n R negate normal component i t mask c := by
  let J := measure I f n R negate normal component i t mask c
  change (V19InstrumentReflection.gates J (unitary J) true).initᴴ *
    (V19InstrumentReflection.gates J (unitary J) true).accept *
    (V19InstrumentReflection.gates J (unitary J) true).init = _
  rw [V19InstrumentReflection.compression J (unitary J) (unitary_initialized J)]
  simp only [J, V19GuessEffect.guessingInstrument, readEffect_sqrt]

theorem native_test_compression :
    let G := nativeDilation I f n R negate normal component i t mask c
    (init G)ᴴ * projectA G * init G =
      ((1/4 : ℂ) • (1 : Operator 1)) ⊗ₖ (1 : Operator C.memory) +
        ((1/2 : ℂ) • (1 : Operator 1)) ⊗ₖ (effect I f n R negate normal component i t mask c) := by
  dsimp only
  rw [test_compression, native_compression]

end Concrete

end
end OwfCommit.V19NativeGuessRepair
