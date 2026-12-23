import V19CHVControlledRead
import V19SourceTerminal

/-! Build the terminal histories from the output of a pure physical prefix.
The physical controlled read keeps the entire abort register. -/
namespace OwfCommit.V19PhysicalCHVPreparation

open TerminalWitness NativeSourceInversion
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19CHVControlledRead.interpret from V19CHVControlledRead
open private OwfCommit.V19CHVTerminalRead.proceed_pure from V19CHVTerminalRead
open private OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext from V19HeavyWitnessInstrument

/-- All circuit data used by the terminal gates, prior to running the
prefix. Neither a branch state nor a branch probability is prescribed. -/
structure Branch (Y : Type) where
  inputs : ℕ
  outputs : ℕ
  indices : ℕ
  witnesses : ℕ
  observations : ℕ
  labels : ℕ
  experiment : Experiment (Fin inputs) (Fin outputs) (Fin indices)
    (Fin witnesses) (Fin observations) (Fin labels)
  labelInjective : Function.Injective experiment.label
  target : Fin labels
  heavy : Fin witnesses → Prop
  decode : Fin witnesses → Y

variable {Y Abort : Type} [Fintype Abort] {count : ℕ} (B : Fin count → Branch Y)

abbrev Live := Σ j : Fin count, Fin (B j).inputs
abbrev Input (Abort : Type) := Abort ⊕ Live B

/-- Project onto the live history without measuring any terminal witness. -/
def project (ψ : State (Input B Abort)) (j : Fin count) : State (Fin (B j).inputs) :=
  WithLp.toLp 2 fun i => ψ (.inr ⟨j,i⟩)

def aborted (ψ : State (Input B Abort)) : State Abort :=
  WithLp.toLp 2 fun a => ψ (.inl a)

def weight (ψ : State (Input B Abort)) (j : Fin count) : ℝ := ‖project B ψ j‖^2

/-- Positive histories have unit-norm conditional inputs. An unreachable
history has the zero vector, even if its input space is zero dimensional. -/
def conditional (ψ : State (Input B Abort)) (j : Fin count) : State (Fin (B j).inputs) :=
  ((‖project B ψ j‖ : ℂ)⁻¹) • project B ψ j

omit [Fintype Abort] in
theorem reconstruct (ψ : State (Input B Abort)) (j : Fin count) :
    (‖project B ψ j‖ : ℂ) • conditional B ψ j = project B ψ j := by
  by_cases h : ‖project B ψ j‖ = 0
  · have hz := norm_eq_zero.mp h
    simp [conditional,hz]
  · unfold conditional
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast h),one_smul]

omit [Fintype Abort] in
theorem conditional_norm (ψ : State (Input B Abort)) (j : Fin count)
    (positive : 0 < weight B ψ j) : ‖conditional B ψ j‖ = 1 := by
  have hz : ‖project B ψ j‖ ≠ 0 := by
    intro h
    simp [weight,h] at positive
  rw [conditional,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hz]

omit [Fintype Abort] in
theorem conditional_zero (ψ : State (Input B Abort)) (j : Fin count)
    (zero : weight B ψ j = 0) : conditional B ψ j = 0 := by
  have hz : ‖project B ψ j‖ = 0 := by simpa [weight] using zero
  simp [conditional,hz]

omit [Fintype Abort] in
private theorem weighted_norm (ψ : State (Input B Abort)) (j : Fin count) :
    weight B ψ j * ‖conditional B ψ j‖^2 = weight B ψ j := by
  rcases (sq_nonneg ‖project B ψ j‖).eq_or_lt with hz | hz
  · have h : weight B ψ j = 0 := hz.symm
    simp [h]
  · rw [conditional_norm B ψ j hz,one_pow,mul_one]

/-- The actual Born weights exhaust the prefix mass together with the
whole abort environment. -/
theorem norm_split (ψ : State (Input B Abort)) :
    ‖aborted B ψ‖^2 + ∑ j, weight B ψ j = ‖ψ‖^2 := by
  simp only [weight,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_sigma]
  rfl

private abbrev terminalBranch (ψ : State (Input B Abort)) (j : Fin count) : SourceTerminalBranch where
  inputs := (B j).inputs
  outputs := (B j).outputs
  indices := (B j).indices
  witnesses := (B j).witnesses
  observations := (B j).observations
  labels := (B j).labels
  experiment := (B j).experiment
  labelInjective := (B j).labelInjective
  target := (B j).target
  state := conditional B ψ j
  heavy := (B j).heavy
  weight := weight B ψ j
  weight_nonneg := sq_nonneg _

/-- The original branch distribution and the conditional inputs are both
derived from the output of the same pure prefix. -/
abbrev decoded (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) : DecodedFamily Y where
  terminal := ⟨count,terminalBranch B ψ,by
    change (∑ j, weight B ψ j * ‖conditional B ψ j‖^2) ≤ 1
    simp_rw [weighted_norm]
    have split := norm_split B ψ
    rw [normalized,one_pow] at split
    linarith [sq_nonneg ‖aborted B ψ‖]⟩
  decode j := (B j).decode

local notation "D" => (decoded B)

/-- The legacy one-dimensional abort interface uses an auxiliary vector.
Its live amplitudes are unchanged. The abort amplitude is only a
representative of the total squared norm of the actual abort register. -/
def compact (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) :
    State (V19CHVControlledRead.Input (D ψ normalized)) :=
  WithLp.toLp 2 fun
    | none => ‖aborted B ψ‖
    | some ⟨j,i⟩ => ψ (.inr ⟨j,i⟩)

theorem compact_live (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1)
    (j : Fin count) (i : Fin (B j).inputs) :
    compact B ψ normalized (some ⟨j,i⟩) = ψ (.inr ⟨j,i⟩) := rfl

private theorem compact_normalized (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) :
    ‖compact B ψ normalized‖ = 1 := by
  have square : ‖compact B ψ normalized‖^2 = ‖ψ‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fintype.sum_option,Fintype.sum_sigma]
    change ‖(‖aborted B ψ‖ : ℂ)‖^2 + (∑ j, ∑ i, ‖project B ψ j i‖^2) = ‖ψ‖^2
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      ← EuclideanSpace.norm_sq_eq]
    exact norm_split B ψ
  nlinarith [norm_nonneg (compact B ψ normalized)]

def prepared (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) :
    V19CHVControlledRead.Prepared (D ψ normalized) where
  state := compact B ψ normalized
  normalized := compact_normalized B ψ normalized
  scale j := ‖project B ψ j‖
  weight j := by
    change ‖(‖project B ψ j‖ : ℂ)‖^2 = weight B ψ j
    simp [weight]
  live j i := (congrArg (fun x : State (Fin (B j).inputs) => x i) (reconstruct B ψ j)).symm

abbrev Output (T : DecodedFamily Y) (Abort : Type) :=
  Abort ⊕ (Σ j : Fin T.terminal.count, V19CHVTerminalGate.Path (T.terminal.branch j))

section Controlled

variable (T : DecodedFamily Y)

private def liveOnly : State (Abort ⊕ (Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs)) →ₗ[ℂ]
    State (V19CHVControlledRead.Input T) where
  toFun φ := WithLp.toLp 2 fun
    | none => 0
    | some x => φ (.inr x)
  map_add' a b := by ext x; cases x <;> simp
  map_smul' c a := by ext x; cases x <;> simp

private def retainedMap :
    State (Abort ⊕ (Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs)) →ₗ[ℂ]
      State (Output T Abort) where
  toFun φ := WithLp.toLp 2 fun
    | .inl a => φ (.inl a)
    | .inr x => V19CHVControlledRead.controlled T (liveOnly T φ) (some x)
  map_add' a b := by
    ext x
    cases x with
    | inl x => rfl
    | inr x =>
      change V19CHVControlledRead.controlled T (liveOnly T (a+b)) (some x) = _
      rw [map_add,map_add]
      rfl
  map_smul' c a := by
    ext x
    cases x with
    | inl x => rfl
    | inr x =>
      change V19CHVControlledRead.controlled T (liveOnly T (c • a)) (some x) = _
      rw [map_smul,map_smul]
      rfl

omit [Fintype Abort] in
private theorem live_norm
    (φ : State (Abort ⊕ (Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs))) :
    (∑ x, ‖V19CHVControlledRead.controlled T (liveOnly T φ) (some x)‖^2) =
      ∑ x : Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs, ‖φ (.inr x)‖^2 := by
  have h := congrArg (fun x : ℝ => x^2) ((V19CHVControlledRead.controlled T).norm_map (liveOnly T φ))
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_option] at h
  change ‖(0 : ℂ)‖^2 + _ = ‖(0 : ℂ)‖^2 + _ at h
  exact add_left_cancel h

/-- The actual controlled terminal continues the live branches and keeps
every abort-basis coordinate coherent. -/
def retainedGate : State (Abort ⊕ (Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs)) →ₗᵢ[ℂ]
    State (Output T Abort) where
  toLinearMap := retainedMap T
  norm_map' φ := by
    have square : ‖retainedMap T φ‖^2 = ‖φ‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
      apply congrArg₂ (· + ·) rfl
      exact live_norm T φ
    nlinarith [norm_nonneg (retainedMap T φ),norm_nonneg φ]

theorem retained_abort
    (φ : State (Abort ⊕ (Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs))) (a : Abort) :
    retainedGate T φ (.inl a) = φ (.inl a) := rfl

abbrev decodeOutput : Output T Abort → Option Y
  | .inl _ => none
  | .inr x => OwfCommit.V19CHVControlledRead.interpret T (some x)

def retainedRun (φ : State (Abort ⊕ (Σ j : Fin T.terminal.count, Fin (T.terminal.branch j).inputs))) :
    PMF (Option Y) :=
  V19CHVTerminalRead.basis (retainedGate T φ) (decodeOutput T)

end Controlled

open private OwfCommit.V19CHVControlledRead.piece from V19CHVControlledRead

theorem retained_live (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1)
    (x : Σ j : Fin (D ψ normalized).terminal.count, V19CHVTerminalGate.Path ((D ψ normalized).terminal.branch j)) :
    retainedGate (D ψ normalized) ψ (.inr x) =
      V19CHVControlledRead.controlled (D ψ normalized) (compact B ψ normalized) (some x) := by
  rcases x with ⟨j,x⟩
  change V19CHVTerminalGate.gate _ (OwfCommit.V19CHVControlledRead.piece _ j (liveOnly _ ψ)) x =
    V19CHVTerminalGate.gate _ (OwfCommit.V19CHVControlledRead.piece _ j (compact B ψ normalized)) x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact comparison to the legacy abort coordinate is at decoded
classical output. The physical gate above retains the full abort space. -/
theorem retainedRun_eq [Fintype Y] (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) :
    retainedRun (D ψ normalized) ψ = V19CHVTerminalRead.execute (D ψ normalized) := by
  rw [← V19CHVControlledRead.run_eq _ (prepared B ψ normalized)]
  apply OwfCommit.V19HeavyWitnessInstrument.option_pmf_ext
  intro y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have left := V19CHVTerminalRead.basis_atom (retainedGate (D ψ normalized) ψ) (decodeOutput (D ψ normalized)) y
  have right := V19CHVTerminalRead.basis_atom (V19CHVControlledRead.controlled (D ψ normalized)
    (compact B ψ normalized)) (OwfCommit.V19CHVControlledRead.interpret (D ψ normalized)) y
  have hl : ‖retainedGate (D ψ normalized) ψ‖ = 1 :=
    ((retainedGate (D ψ normalized)).norm_map ψ).trans normalized
  have hr : ‖V19CHVControlledRead.controlled (D ψ normalized) (compact B ψ normalized)‖ = 1 :=
    ((V19CHVControlledRead.controlled (D ψ normalized)).norm_map _).trans (compact_normalized B ψ normalized)
  rw [hl,one_pow,one_mul] at left
  rw [hr,one_pow,one_mul] at right
  change ((V19CHVTerminalRead.basis (retainedGate (D ψ normalized) ψ)
    (decodeOutput (D ψ normalized))) (some y)).toReal = _
  rw [left]
  change _ = ((V19CHVTerminalRead.basis (V19CHVControlledRead.controlled (D ψ normalized)
    (compact B ψ normalized)) (OwfCommit.V19CHVControlledRead.interpret (D ψ normalized))) (some y)).toReal
  rw [right]
  have abort : OwfCommit.V19CHVControlledRead.interpret (D ψ normalized) none ≠ some y := by
    simp [OwfCommit.V19CHVControlledRead.interpret]
  simp only [eventMass,Fintype.sum_sum_type,Fintype.sum_option,decodeOutput,abort,
    reduceCtorEq,ite_false,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : OwfCommit.V19CHVControlledRead.interpret (D ψ normalized) (some x) = some y
  · simp only [ite_eq_left h,retained_live B ψ normalized x]
  · simp only [ite_eq_right h]

/-- Each successful joint decode has precisely its mass in the measured
physical output. This requires no condition on fingerprint seeds. -/
theorem returned_atom [Fintype Y] (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) (y : Y) :
    (retainedRun (D ψ normalized) ψ (some y)).toReal = (D ψ normalized).mass y := by
  rw [retainedRun_eq,V19CHVTerminalRead.execute_atom]

/-- Forget the decoded seed by summing its actual masses. No independence
of the seed is needed for the physical preimage law. -/
theorem preimage_atom {X Seed : Type} [Fintype X] [Fintype Seed]
    (B : Fin count → Branch (X × Seed)) (ψ : State (Input B Abort)) (normalized : ‖ψ‖ = 1) (x : X) :
    ((V19CHVTerminalRead.proceed (retainedRun (decoded B ψ normalized) ψ)
      (fun p => PMF.pure (some p.1))) (some x)).toReal =
      ∑ g : Seed, (decoded B ψ normalized).mass (x,g) := by
  rw [OwfCommit.V19CHVTerminalRead.proceed_pure _ Prod.fst,Fintype.sum_prod_type]
  simp only [returned_atom]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ ne
    simp [ne]
  · simp

/-- A supplied normalized pure input and physical isometry produce the
same terminal semantics at their actual output. -/
theorem prefix_output_law [Fintype Y] {A : Type} [Fintype A]
    (U : State A →ₗᵢ[ℂ] State (Input B Abort)) (initial : State A) (normalized : ‖initial‖ = 1) :
    let h : ‖U initial‖ = 1 := (U.norm_map initial).trans normalized
    retainedRun (decoded B (U initial) h) (U initial) =
      V19CHVTerminalRead.execute (decoded B (U initial) h) :=
  retainedRun_eq B (U initial) ((U.norm_map initial).trans normalized)

section SourceWire

open InteractiveHashing NativeIHSource V19Parameters V19SourceExtraction

set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

variable {n d contexts seeds range : ℕ} (cut : Fin contexts → Fin n) (law : PMF (Fin contexts))
  (f : Bits n → Bits d) (normal : output n 0 < n) (F : Fingerprints d range)
  (registers : Fin seeds ≃ Fin F.experiment.seeds)

local notation "Format" => (V19SourceExtraction.format cut law f normal F registers)
local notation "Schedule" => (V19SourceExtraction.schedule (d := d) cut law)

/-- The source verifier, both endpoint wirings and the continuation,
with the prefix state and its weight still absent. -/
structure WireBranch (v : (Schedule).Context) where
  inputs : ℕ
  outputs : ℕ
  witnesses : ℕ
  transcript : PublicTranscript (pivots n d) (output n 0)
  decode : Fin witnesses → Bits n × Fin seeds × (Format).Seed v.1
  first : Fin inputs → Opening (Fin (2^output n 0)) (Fin witnesses)
  last : Fin outputs → Opening (Fin (2^output n 0)) (Fin witnesses)
  resume : Record (Fin (2^output n 0)) (Fin (seeds*range)) →
    State (Fin inputs) →ₗᵢ[ℂ] State (Fin outputs)
  firstValid : ∀ i, (first i).valid = true →
    V19SourceTerminal.wireValid cut law f normal F registers v transcript (first i).index
      (decode (first i).witness).1 (decode (first i).witness).2.2
  lastValid : ∀ i, (last i).valid = true →
    V19SourceTerminal.wireValid cut law f normal F registers v transcript (last i).index
      (decode (last i).witness).1 (decode (last i).witness).2.2

variable {cut law f normal F registers}
  {v : TargetSchedule.Context (V19SourceExtraction.schedule (d := d) cut law)}

private def wireCircuit (C : WireBranch cut law f normal F registers v)
    (state : State (Fin C.inputs)) (weight : ℝ) (nonneg : 0 ≤ weight) :
    V19SourceTerminal.Circuit cut law f normal F registers v where
  inputs := C.inputs
  outputs := C.outputs
  witnesses := C.witnesses
  transcript := C.transcript
  decode := C.decode
  first := C.first
  last := C.last
  resume := C.resume
  state := state
  weight := weight
  weight_nonneg := nonneg
  firstValid := C.firstValid
  lastValid := C.lastValid

/-- Interpret only the endpoint data through the native source verifier.
The vector and weight slots of the verifier's legacy record are not used. -/
abbrev wireCode (C : WireBranch cut law f normal F registers v) :
    Branch (Bits n × Fin F.experiment.seeds) :=
  let c := wireCircuit C 0 0 le_rfl
  let b := c.branch
  { inputs := C.inputs, outputs := C.outputs, indices := 2^output n 0, witnesses := C.witnesses
    observations := seeds*range, labels := 2^labelWidth n d, experiment := b.experiment
    labelInjective := b.labelInjective, target := b.target, heavy := b.heavy
    decode := fun w => ((C.decode w).1,registers (C.decode w).2.1) }

variable (W : Fin count → WireBranch cut law f normal F registers v)

local notation "Code" => (fun j => wireCode (W j))

abbrev WireInput (Abort : Type) := Input Code Abort

variable (ψ : State (WireInput W Abort)) (normalized : ‖ψ‖ = 1)

private def physicalBranches (j : Fin count) : V19SourceTerminal.Circuit cut law f normal F registers v :=
  wireCircuit (W j) (conditional Code ψ j) (weight Code ψ j) (sq_nonneg _)

private theorem physicalMass (normalized : ‖ψ‖ = 1) :
    (∑ j, (physicalBranches W ψ j).weight * ‖(physicalBranches W ψ j).state‖^2) ≤ 1 :=
  (decoded Code ψ normalized).terminal.subnormalized

theorem wire_decoded :
    V19SourceTerminal.decoded (physicalBranches W ψ) (physicalMass W ψ normalized) =
      decoded Code ψ normalized := rfl

/-- The target readout uses actual wire validity and projected prefix
states. Freshness is a property of the returned seed rows of that run. -/
def targetReadout
    (fresh : ∀ x g, (decoded Code ψ normalized).mass (x,g) =
      F.experiment.seedMass g * ∑ g', (decoded Code ψ normalized).mass (x,g')) :
    TargetReadout f F ((Schedule).heavy f v.1) (fun y => (Schedule).label v.1 v.2.1 y = v.2.2) where
  measured := decoded Code ψ normalized
  good j w _ := (physicalBranches W ψ j).good w
  heavyClass _ _ _ := Iff.rfl
  verified j w pos := (physicalBranches W ψ j).verified w pos
  fresh := fresh

theorem target_measured
    (fresh : ∀ x g, (decoded Code ψ normalized).mass (x,g) =
      F.experiment.seedMass g * ∑ g', (decoded Code ψ normalized).mass (x,g')) :
    (targetReadout W ψ normalized fresh).measured = decoded Code ψ normalized := rfl

abbrev wirePrepared
    (fresh : ∀ x g, (decoded Code ψ normalized).mass (x,g) =
      F.experiment.seedMass g * ∑ g', (decoded Code ψ normalized).mass (x,g')) :
    V19CHVControlledRead.Prepared (targetReadout W ψ normalized fresh).measured :=
  prepared Code ψ normalized

/-- Measure the actual retained-abort terminal gate and read the preimage.
The law includes all aborts and agrees with the induced native target law. -/
theorem target_output_law
    (fresh : ∀ x g, (decoded Code ψ normalized).mass (x,g) =
      F.experiment.seedMass g * ∑ g', (decoded Code ψ normalized).mass (x,g')) :
    let T := targetReadout W ψ normalized fresh
    V19CHVTerminalRead.proceed (retainedRun (decoded Code ψ normalized) ψ)
      (fun p => PMF.pure (some p.1)) =
      finishLaw T.preimageMass T.preimageMass_nonneg T.preimageMass_total := by
  dsimp only
  rw [retainedRun_eq, ← target_measured W ψ normalized fresh]
  exact V19CHVTerminalRead.preimage_law (targetReadout W ψ normalized fresh)

end SourceWire

end
end OwfCommit.V19PhysicalCHVPreparation
