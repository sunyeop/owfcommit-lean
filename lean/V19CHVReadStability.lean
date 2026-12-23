import V19ApproximateInverter

/-! Event stability of the actual coherent CHV terminal read, including
abort and all classical decoding. -/
namespace OwfCommit.V19CHVReadStability

open TerminalWitness NativeSourceInversion
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext from V19HeavyWitnessInstrument
open private OwfCommit.V19CHVControlledRead.interpret from V19CHVControlledRead

section Basis

variable {A : Type} [Fintype A]

private def projection (accept : A → Prop) : State A →ₗ[ℂ] State A where
  toFun ψ := WithLp.toLp 2 (fun i => if accept i then ψ i else 0)
  map_add' ψ φ := by
    ext i
    change (if accept i then ψ i + φ i else 0) =
      (if accept i then ψ i else 0) + (if accept i then φ i else 0)
    by_cases h : accept i <;> simp [h]
  map_smul' c ψ := by
    ext i
    change (if accept i then c * ψ i else 0) = c * (if accept i then ψ i else 0)
    by_cases h : accept i <;> simp [h]

private theorem event_norm (accept : A → Prop) (ψ : State A) :
    eventMass accept ψ = ‖projection accept ψ‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro i _
  change (if accept i then ‖ψ i‖^2 else 0) = ‖if accept i then ψ i else 0‖^2
  by_cases h : accept i <;> simp [h]

private theorem projection_contractive (accept : A → Prop) (ψ : State A) :
    ‖projection accept ψ‖ ≤ ‖ψ‖ := by
  have square := eventMass_le accept ψ
  rw [event_norm] at square
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp square

/-- Born event masses are uniformly stable under a normalized state
perturbation. This also covers the complement of any acceptance event. -/
theorem eventMass_stability (accept : A → Prop) (ψ φ : State A)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |eventMass accept ψ - eventMass accept φ| ≤ 2*‖ψ-φ‖ := by
  let P := projection accept
  have first := projection_contractive accept ψ
  have second := projection_contractive accept φ
  have changeNorm := (abs_norm_sub_norm_le (P ψ) (P φ)).trans
    (show ‖P ψ-P φ‖ ≤ ‖ψ-φ‖ from by rw [← P.map_sub]; exact projection_contractive accept _)
  rw [event_norm,event_norm]
  change |‖P ψ‖^2-‖P φ‖^2| ≤ _
  rw [show ‖P ψ‖^2-‖P φ‖^2 = (‖P ψ‖-‖P φ‖)*(‖P ψ‖+‖P φ‖) by ring,
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact (mul_le_mul changeNorm (show ‖P ψ‖+‖P φ‖ ≤ 2 by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans_eq (mul_comm ..)

private def basisLaw (ψ : State A) (norm : ‖ψ‖ = 1) : PMF A :=
  PMF.ofFintype (fun i => ENNReal.ofReal (‖ψ i‖^2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖ψ i‖),← EuclideanSpace.norm_sq_eq,
      norm,one_pow,ENNReal.ofReal_one])

private theorem basisLaw_atom (ψ : State A) (norm : ‖ψ‖ = 1) (i : A) :
    basisLaw ψ norm i = ENNReal.ofReal (‖ψ i‖^2) := PMF.ofFintype_apply _ _

private theorem sample_eq (ψ : State A) (norm : ‖ψ‖ = 1) :
    V19CHVTerminalRead.sample (‖ψ‖^2) (fun i => ‖ψ i‖^2) (fun _ => sq_nonneg _)
      (EuclideanSpace.norm_sq_eq ψ).ge = (basisLaw ψ norm).map some := by
  apply OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext
  intro i
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have atom := V19CHVTerminalRead.sample_atom (‖ψ‖^2) (fun i => ‖ψ i‖^2) (fun _ => sq_nonneg _)
    (EuclideanSpace.norm_sq_eq ψ).ge i
  conv at atom => lhs; arg 1; rw [norm,one_pow]
  rw [one_mul] at atom
  rw [atom,PMF.map_apply,tsum_eq_single i]
  · simp [basisLaw_atom]
  · intro j different
    simp [Ne.symm different]

/-- Classical decoding of a normalized terminal basis sample preserves
the exact probability of each Boolean event, including events on abort. -/
theorem basis_event {Y : Type} (decode : A → Option Y) (event : Option Y → Bool)
    (ψ : State A) (norm : ‖ψ‖ = 1) :
    (((V19CHVTerminalRead.basis ψ decode).map event) true).toReal =
       eventMass (fun i => event (decode i) = true) ψ := by
  rw [V19CHVTerminalRead.basis,V19CHVTerminalRead.proceed,sample_eq ψ norm,PMF.bind_map]
  change ((((basisLaw ψ norm).bind (PMF.pure ∘ decode)).map event) true).toReal = _
  rw [PMF.bind_pure_comp,PMF.map_comp,PMF.map_apply,tsum_fintype,
    ENNReal.toReal_sum (fun i _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · simp)]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : event (decode i) = true
  · simp [h,basisLaw_atom]
  · simp [h]

/-- A fixed classical decoder and arbitrary Boolean event do not amplify
the normalized state error beyond twice its Euclidean norm. -/
theorem basis_stability {Y : Type} (decode : A → Option Y) (event : Option Y → Bool)
    (ψ φ : State A) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |(((V19CHVTerminalRead.basis ψ decode).map event) true).toReal -
       (((V19CHVTerminalRead.basis φ decode).map event) true).toReal| ≤ 2*‖ψ-φ‖ := by
  rw [basis_event decode event ψ hψ,basis_event decode event φ hφ]
  exact eventMass_stability _ ψ φ hψ hφ

/-- Compose an error in the prepared prefix with an error in the final
implemented isometry on the input used for the second execution. -/
theorem basis_isometry_event {I Y : Type} [Fintype I]
    (U V : State I →ₗᵢ[ℂ] State A) (decode : A → Option Y) (event : Option Y → Bool)
    (ψ φ : State I) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |(((V19CHVTerminalRead.basis (U ψ) decode).map event) true).toReal -
       (((V19CHVTerminalRead.basis (V φ) decode).map event) true).toReal| ≤
      2*(‖ψ-φ‖ + ‖U φ-V φ‖) := by
  have stage := basis_stability decode event (U ψ) (V φ) ((U.norm_map ψ).trans hψ) ((V.norm_map φ).trans hφ)
  have diff : U ψ - V φ = U (ψ-φ) + (U φ-V φ) := by rw [U.map_sub]; abel
  exact stage.trans (mul_le_mul_of_nonneg_left
    (by simpa only [diff,U.norm_map] using norm_add_le (U (ψ-φ)) (U φ-V φ)) (by norm_num))

end Basis

section Controlled

open V19CHVControlledRead

variable {Y : Type} (D : DecodedFamily Y)

/-- The stability bound applies to the actual controlled CHV run. It
includes the failure coordinate and both physical decoder branches. -/
theorem run_event (event : Option Y → Bool) (ψ φ : State (Input D))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |(((run D ψ).map event) true).toReal - (((run D φ).map event) true).toReal| ≤ 2*‖ψ-φ‖ := by
  let U := controlled D
  have bound := basis_stability (OwfCommit.V19CHVControlledRead.interpret D) event
    (U ψ) (U φ) ((U.norm_map ψ).trans hψ) ((U.norm_map φ).trans hφ)
  rw [← U.map_sub,U.norm_map] at bound
  exact bound

/-- Keep the actual classical decoder while substituting a synthesized
isometry with the same physical input and output registers. -/
def implementedRun (V : State (Input D) →ₗᵢ[ℂ] State (Output D)) (ψ : State (Input D)) : PMF (Option Y) :=
  V19CHVTerminalRead.basis (V ψ) (OwfCommit.V19CHVControlledRead.interpret D)

theorem implementedRun_event (V : State (Input D) →ₗᵢ[ℂ] State (Output D)) (event : Option Y → Bool)
    (ψ φ : State (Input D)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |(((run D ψ).map event) true).toReal - (((implementedRun D V φ).map event) true).toReal| ≤
      2*(‖ψ-φ‖ + ‖controlled D φ-V φ‖) :=
  basis_isometry_event (controlled D) V (OwfCommit.V19CHVControlledRead.interpret D) event ψ φ hψ hφ

private theorem proceed_map {Y Z : Type} (p : PMF (Option Y)) (decode : Y → Z) :
    V19CHVTerminalRead.proceed p (fun y => PMF.pure (some (decode y))) = p.map (Option.map decode) := by
  rw [V19CHVTerminalRead.proceed,← PMF.bind_pure_comp]
  apply congrArg (PMF.bind p)
  funext x
  cases x <;> rfl

/-- In particular the same bound holds after the real terminal's
preimage-only projection, without discarding the abort atom. -/
theorem preimage_event {X : Type} (decode : Y → X) (event : Option X → Bool) (ψ φ : State (Input D))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |(((V19CHVTerminalRead.proceed (run D ψ) (fun y => PMF.pure (some (decode y)))).map event) true).toReal -
       (((V19CHVTerminalRead.proceed (run D φ) (fun y => PMF.pure (some (decode y)))).map event) true).toReal| ≤
      2*‖ψ-φ‖ := by
  simp only [proceed_map,PMF.map_comp]
  exact run_event D (event ∘ Option.map decode) ψ φ hψ hφ

/-- The same synthesis error controls the event after the implemented
terminal output is projected onto its preimage coordinate. -/
theorem implemented_preimage_event {X : Type} (V : State (Input D) →ₗᵢ[ℂ] State (Output D))
    (decode : Y → X) (event : Option X → Bool) (ψ φ : State (Input D))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    |(((V19CHVTerminalRead.proceed (run D ψ) (fun y => PMF.pure (some (decode y)))).map event) true).toReal -
       (((V19CHVTerminalRead.proceed (implementedRun D V φ) (fun y => PMF.pure (some (decode y)))).map event) true).toReal| ≤
      2*(‖ψ-φ‖ + ‖controlled D φ-V φ‖) := by
  simp only [proceed_map,PMF.map_comp]
  exact implementedRun_event D V (event ∘ Option.map decode) ψ φ hψ hφ

/-- Use the local synthesis bound with the approximate inverter's
notion of statistical error. -/
theorem implemented_close (V : State (Input D) →ₗᵢ[ℂ] State (Output D))
    (ψ φ : State (Input D)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    V19ApproximateInverter.Close (run D ψ) (implementedRun D V φ)
      (2*(‖ψ-φ‖ + ‖controlled D φ-V φ‖)) :=
  fun event => implementedRun_event D V event ψ φ hψ hφ

/-- The approximate-inverter bound survives the physical preimage readout
and maps the abort atom to itself. -/
theorem implemented_preimage_close {X : Type} (V : State (Input D) →ₗᵢ[ℂ] State (Output D))
    (decode : Y → X) (ψ φ : State (Input D)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    V19ApproximateInverter.Close
      (V19CHVTerminalRead.proceed (run D ψ) (fun y => PMF.pure (some (decode y))))
      (V19CHVTerminalRead.proceed (implementedRun D V φ) (fun y => PMF.pure (some (decode y))))
      (2*(‖ψ-φ‖ + ‖controlled D φ-V φ‖)) := by
  simp only [proceed_map]
  exact V19ApproximateInverter.readout (implemented_close D V ψ φ hψ hφ) (Option.map decode)

end Controlled

end
end OwfCommit.V19CHVReadStability
