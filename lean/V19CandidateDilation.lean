import V19InverterWordCertificate
import V19CHVSourceInput
import V19HeavyBasisLaw
import V19SZKForwardLift

/-! Finite coherent candidate readout. The output wires use the fixed gate set's
computational coordinates. Private histories and the purifying reference remain in
the environment through the last unitary. -/
namespace OwfCommit.V19CandidateDilation

open ClassicalInteraction Matrix ProverInstruments RewindCircuit TwoPhaseCommitment
open V19HeavyParentInstrument InstrumentDilation V19UniformInverter
open SourceStopExecution
open scoped Classical ComplexOrder ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

open private OwfCommit.V19CHVQueryExecution.includeBasis from V19CHVQueryExecution
open private OwfCommit.V19SourceInstrument.map_apply_injective from V19SourceInstrument
open private OwfCommit.V19UniformInverter.state_eq from V19UniformInverter
open private OwfCommit.InstrumentDilation.inner_column from InstrumentDilation

def layout : Readout := ⟨0, 1⟩

theorem layout_fits (n e : ℕ) : layout.Fits n (n+1+e) := by
  simp only [layout, Readout.Fits]
  omega

private def outputBits {n : ℕ} (x : Option (Bits n)) : Bits (n+1) :=
  Fin.cons x.isSome (x.getD (fun _ => false))

private def wires {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n))
    (j : Fin w) : Bits (n+1+e) :=
  Fin.append (outputBits (read j)) ((V19FiniteGateSet.basis e).symm (Fin.castLE h j))

/-- Write the candidate flag and bits, retaining the complete original basis index
in the suffix. In particular, all abort histories stay orthogonal. -/
def placement {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) :
    Fin w ↪ Fin (2^(n+1+e)) where
  toFun j := V19FiniteGateSet.basis _ (wires h read j)
  inj' := by
    intro i j same
    have point := (V19FiniteGateSet.basis _).injective same
    have env : (V19FiniteGateSet.basis e).symm (Fin.castLE h i) =
        (V19FiniteGateSet.basis e).symm (Fin.castLE h j) := by
      funext k
      simpa only [wires, Fin.append_right] using congrFun point (Fin.natAdd (n+1) k)
    exact Fin.ext (congrArg (fun a : Fin (2^e) => a.val) ((V19FiniteGateSet.basis e).symm.injective env))

theorem read_placement {n e w : ℕ} (h : w ≤ 2^e) (read : Fin w → Option (Bits n)) (j : Fin w) :
    layout.read n (n+1+e) (placement h read j) = read j := by
  change layout.read n _ (V19FiniteGateSet.basis _ (wires h read j)) = _
  rw [Readout.read_basis layout (layout_fits n e)]
  have flag : wires h read j ⟨0, by omega⟩ = (read j).isSome := by
    change wires h read j (Fin.castAdd e (0 : Fin (n+1))) = _
    rw [wires, Fin.append_left, outputBits, Fin.cons_zero]
  have data (i : Fin n) : wires h read j ⟨1+i.val, by omega⟩ = (read j).getD (fun _ => false) i := by
    have eq : (⟨1+i.val, by omega⟩ : Fin (n+1+e)) = Fin.castAdd e i.succ := by
      apply Fin.ext
      simp
      omega
    rw [eq, wires, Fin.append_left, outputBits, Fin.cons_succ]
  change (if wires h read j ⟨0, by omega⟩ then some (fun i : Fin n => wires h read j ⟨1+i.val, by omega⟩)
    else none) = _
  simp only [flag, data]
  cases read j <;> rfl

def embedded {w b : ℕ} (f : Fin w ↪ Fin b) (ρ : State w) : State b :=
  let E := V19SZKForwardLift.injection f
  ⟨E * ρ.density * Eᴴ, ρ.positive.mul_mul_conjTranspose_same _, by
    rw [Matrix.trace_mul_cycle, V19SZKForwardLift.injection_gram, Matrix.one_mul, ρ.normalized]⟩

private theorem injection_entry {w b : ℕ} (f : Fin w ↪ Fin b) (i : Fin b) (j : Fin w) :
    V19SZKForwardLift.injection f i j = if i = f j then 1 else 0 := rfl

private theorem embedded_in_range {w b : ℕ} (f : Fin w ↪ Fin b) (ρ : State w) (i j : Fin w) :
    (embedded f ρ).density (f i) (f j) = ρ.density i j := by
  have left (k : Fin w) := show (V19SZKForwardLift.injection f * ρ.density) (f i) k = ρ.density i k by
    simp [Matrix.mul_apply, injection_entry, f.injective.eq_iff, eq_comm (a := i)]
  change (V19SZKForwardLift.injection f * ρ.density * (V19SZKForwardLift.injection f)ᴴ) _ _ = _
  rw [Matrix.mul_apply]
  simp [left, Matrix.conjTranspose_apply,
    injection_entry, f.injective.eq_iff, eq_comm (a := j), mul_ite]

theorem embedded_basis {w b : ℕ} (f : Fin w ↪ Fin b) (ρ : State w) :
    Quantum.basis (embedded f ρ) = (Quantum.basis ρ).map f := by
  ext i
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hi
    rw [OwfCommit.V19SourceInstrument.map_apply_injective _ _ f.injective,
      Quantum.basis_apply, Quantum.basis_apply, embedded_in_range]
  · have ne (j : Fin w) : i ≠ f j := fun eq => hi ⟨j,eq.symm⟩
    rw [PMF.map_apply,Quantum.basis_apply]
    simp [ne, embedded, Matrix.mul_apply, Matrix.conjTranspose_apply, injection_entry]

private abbrev decode {n m : ℕ} (P : Program (Option (Bits n)) m)
    (j : Fin (m * workspace P.instrument)) : Option (Bits n) :=
  (V19TrialDilation.readLabel P.instrument j).bind P.report

theorem canonical_law {n m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m) :
    (Quantum.basis (Quantum.rotate (V19TrialDilation.forward P.instrument)
      (V19HeavyBasisLaw.initialized P.instrument ρ))).map (decode P) = V19CHVJointOracle.labels P ρ := by
  change (Quantum.basis (Quantum.rotate (V19TrialDilation.forward P.instrument)
    (V19HeavyBasisLaw.initialized P.instrument ρ))).map ((fun x => x.bind P.report) ∘
      V19TrialDilation.readLabel P.instrument) = _
  rw [← PMF.map_comp,V19HeavyBasisLaw.measure_forward,PMF.map_comp,V19CHVJointOracle.labels,Program.run_labels]
  rfl

theorem padded_law {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : m * workspace P.instrument ≤ 2^e) :
    (Quantum.basis (embedded (placement h (decode P)) (Quantum.rotate (V19TrialDilation.forward P.instrument)
      (V19HeavyBasisLaw.initialized P.instrument ρ)))).map (layout.read n (n+1+e)) =
      V19CHVJointOracle.labels P ρ := by
  rw [embedded_basis,PMF.map_comp,← canonical_law P ρ]
  exact congrArg (PMF.map · _) (funext (read_placement h (decode P)))

def pureState {w : ℕ} (ψ : OpeningSpace w) (unit : ‖ψ‖ = 1) : State w where
  density := Matrix.vecMulVec (fun j => ψ j) (star fun j => ψ j)
  positive := Matrix.posSemidef_vecMulVec_self_star _
  normalized := by
    change (∑ i, ψ i * star (ψ i)) = 1
    simp_rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq ψ, unit]
    norm_num

private def systemIndex {w r : ℕ} (j : Fin (w*r)) : Fin w := (finProdFinEquiv.symm j).1

/-- Erasing the basis value of a finite reference agrees exactly with the
partial trace, for any unit vector, including entangled inputs. -/
theorem forget_reference {w r : ℕ} (ψ : OpeningSpace (w*r)) (unit : ‖ψ‖ = 1) (ρ : State w)
    (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density) :
    (Quantum.basis (pureState ψ unit)).map systemIndex = Quantum.basis ρ := by
  ext i
  rw [PMF.map_apply, tsum_fintype, ← (finProdFinEquiv : Fin w × Fin r ≃ Fin (w*r)).sum_comp,
    Fintype.sum_prod_type, Quantum.basis_apply]
  simp only [systemIndex, Equiv.symm_apply_apply, Quantum.basis_apply]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg, ← Complex.re_sum, ← same]
    · simp only [pureState, SourceRootReadout.reduced, Matrix.sum_apply, Matrix.submatrix_apply,
        PurifiedReadoutLaw.pureDensity, Matrix.vecMulVec_apply, Pi.star_apply]
    · intro j _
      exact (Complex.nonneg_iff.mp ((pureState ψ unit).positive.diag_nonneg
        (i := finProdFinEquiv (i,j)))).1
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

private theorem coherent_reduced {n m r : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (ψ : OpeningSpace (m*r)) (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density) :
    SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity (V19CHVSourceInput.coherent P ψ)) =
      (Quantum.rotate (V19TrialDilation.forward P.instrument)
        (V19HeavyBasisLaw.initialized P.instrument ρ)).density := by
  rw [V19CHVSourceInput.coherent_density, V19HeavyBasisLaw.forward_density]
  change SourceRootReadout.reduced (PurifiedReadoutLaw.initializedDensity (embed P.instrument) _) = _
  rw [PurifiedReadoutLaw.reduced_initialize, same]

theorem coherent_law_of_reduced {n m r : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (ψ : OpeningSpace (m*r)) (unit : ‖ψ‖ = 1)
    (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density) :
    (Quantum.basis (pureState (V19CHVSourceInput.coherent P ψ)
      ((V19CHVSourceInput.coherent_norm P ψ).trans unit))).map
      (decode P ∘ systemIndex) = V19CHVJointOracle.labels P ρ := by
  rw [← PMF.map_comp, forget_reference _ _ _ (coherent_reduced P ρ ψ same), canonical_law]

/-- Candidate law of the actual initialized Kraus column, with purification
of the original native input. Every failure branch keeps its weight. -/
theorem coherent_law {n m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m) :
    (Quantum.basis (pureState (V19CHVSourceInput.initial P ρ) (V19CHVSourceInput.initial_unit P ρ))).map
      (decode P ∘ systemIndex) = V19CHVJointOracle.labels P ρ :=
  coherent_law_of_reduced P ρ (purify ρ.density ρ.positive) (purify_norm _ _ ρ.normalized)
    (V19CHVSourceInput.input_density ρ)

/-- Retain the supplied reference, as well as the Kraus record and private
memory, in the physical output suffix. -/
def physicalOutputFor {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ψ : OpeningSpace (m*r))
    (unit : ‖ψ‖ = 1) (h : V19CHVSourceInput.dimension P r ≤ 2^e) : State (2^(n+1+e)) :=
  embedded (placement h (decode P ∘ systemIndex))
    (pureState (V19CHVSourceInput.coherent P ψ) ((V19CHVSourceInput.coherent_norm P ψ).trans unit))

theorem physical_law_of_reduced {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (ψ : OpeningSpace (m*r)) (unit : ‖ψ‖ = 1)
    (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    (Quantum.basis (physicalOutputFor P ψ unit h)).map (layout.read n (n+1+e)) =
      V19CHVJointOracle.labels P ρ := by
  rw [physicalOutputFor, embedded_basis, PMF.map_comp, ← coherent_law_of_reduced P ρ ψ unit same]
  exact congrArg (PMF.map · _) (funext (read_placement h (decode P ∘ systemIndex)))

/-- The full coherent output in physical bit order, with the Kraus record,
private memory, and purifying reference retained in the suffix. -/
def physicalOutput {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) : State (2^(n+1+e)) :=
  physicalOutputFor P (purify ρ.density ρ.positive) (purify_norm _ _ ρ.normalized) h

theorem physical_law {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) :
    (Quantum.basis (physicalOutput P ρ h)).map (layout.read n (n+1+e)) =
      V19CHVJointOracle.labels P ρ :=
  physical_law_of_reduced P ρ (purify ρ.density ρ.positive) (purify_norm _ _ ρ.normalized)
    (V19CHVSourceInput.input_density ρ) h

theorem terminal_law {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) :
    V19InverterGateError.evolve (terminalChannel layout n (n+1+e)) (physicalOutput P ρ h) =
      V19InverterBornCode.register (V19CHVJointOracle.labels P ρ) := by
  apply OwfCommit.V19UniformInverter.state_eq
  change (labelChannel (layout.read n (n+1+e))).apply (physicalOutput P ρ h).density = _
  rw [labelChannel_density, physical_law]

/-- The padded Kraus column for a supplied purification in any finite reference space. -/
def physicalColumnFor {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ψ : OpeningSpace (m*r))
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) : Fin (2^(n+1+e)) → ℂ :=
  V19SZKForwardLift.injection (placement h (decode P ∘ systemIndex)) *ᵥ
    (fun i => V19CHVSourceInput.coherent P ψ i)

/-- The initialized physical column using the canonical input purification. -/
def physicalColumn {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) : Fin (2^(n+1+e)) → ℂ :=
  physicalColumnFor P (purify ρ.density ρ.positive) h

theorem physicalOutputFor_density {n e m r : ℕ} (P : Program (Option (Bits n)) m)
    (ψ : OpeningSpace (m*r)) (unit : ‖ψ‖ = 1) (h : V19CHVSourceInput.dimension P r ≤ 2^e) :
    (physicalOutputFor P ψ unit h).density =
      Matrix.vecMulVec (physicalColumnFor P ψ h) (star (physicalColumnFor P ψ h)) := by
  unfold physicalOutputFor embedded physicalColumnFor pureState
  dsimp only
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem physicalOutput_density {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) :
    (physicalOutput P ρ h).density = Matrix.vecMulVec (physicalColumn P ρ h) (star (physicalColumn P ρ h)) :=
  physicalOutputFor_density P (purify ρ.density ρ.positive) (purify_norm _ _ ρ.normalized) h

private theorem zero_density_after {q : ℕ} (U : unitaryGroup (Fin (2^q)) ℂ) :
    (Quantum.rotate U (zeroState q)).density =
      Matrix.vecMulVec (fun i => U.val i (zeroBasis q)) (star fun i => U.val i (zeroBasis q)) := by
  have left (i j : Fin (2^q)) : (U.val * (zeroState q).density) i j =
      if j = zeroBasis q then U.val i j else 0 := by
    simp [zeroState, mul_diagonal, mul_ite]
  ext i j : 1
  change (U.val * (zeroState q).density * U.valᴴ) i j = _
  simp [Matrix.mul_apply, left, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]

/-- The physical candidate law only depends on the reduced native input
density. The initialized column can retain any finite purifying reference. -/
theorem unitary_law_of_reduced {n e m r : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (ψ : OpeningSpace (m*r)) (unit : ‖ψ‖ = 1)
    (same : SourceRootReadout.reduced (PurifiedReadoutLaw.pureDensity ψ) = ρ.density)
    (h : V19CHVSourceInput.dimension P r ≤ 2^e) (U : unitaryGroup (Fin (2^(n+1+e))) ℂ)
    (column : (fun i => U.val i (zeroBasis (n+1+e))) = physicalColumnFor P ψ h) :
    (Quantum.basis (Quantum.rotate U (zeroState (n+1+e)))).map (layout.read n (n+1+e)) =
      V19CHVJointOracle.labels P ρ := by
  rw [show Quantum.rotate U (zeroState (n+1+e)) = physicalOutputFor P ψ unit h by
    apply OwfCommit.V19UniformInverter.state_eq
    rw [zero_density_after, column, physicalOutputFor_density]]
  exact physical_law_of_reduced P ρ ψ unit same h

/-- An ideal gate word with the specified initialized column has the native
candidate law on the fixed physical wires. The comparison is before readout. -/
theorem unitary_law {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) (U : unitaryGroup (Fin (2^(n+1+e))) ℂ)
    (column : (fun i => U.val i (zeroBasis (n+1+e))) = physicalColumn P ρ h) :
    (Quantum.basis (Quantum.rotate U (zeroState (n+1+e)))).map (layout.read n (n+1+e)) =
      V19CHVJointOracle.labels P ρ :=
  unitary_law_of_reduced P ρ (purify ρ.density ρ.positive) (purify_norm _ _ ρ.normalized)
    (V19CHVSourceInput.input_density ρ) h U column

private theorem physicalColumn_norm {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) : ‖WithLp.toLp 2 (physicalColumn P ρ h)‖ = 1 := by
  let E := V19SZKForwardLift.injection (placement h (decode P ∘ systemIndex))
  change ‖clm E (V19CHVSourceInput.initial P ρ)‖ = 1
  have gram : (clm E).adjoint.comp (clm E) = 1 := by
    rw [← clm_adjoint, ← clm_mul, V19SZKForwardLift.injection_gram, clm_one]
  rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self (clm E)).2 gram,
    V19CHVSourceInput.initial_unit]

/-- Algebraic finite completion on the actual zero-input coordinate. This
existence statement has no uniform synthesis or gate-budget conclusion. -/
theorem unitary_completion {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) :
    ∃ U : unitaryGroup (Fin (2^(n+1+e))) ℂ,
      (fun i => U.val i (zeroBasis (n+1+e))) = physicalColumn P ρ h := by
  let q := n+1+e
  let v : OpeningSpace (2^q) := WithLp.toLp 2 (physicalColumn P ρ h)
  let s : Set (Fin (2^q)) := {zeroBasis q}
  let columns : Fin (2^q) → OpeningSpace (2^q) := fun _ => v
  have orth : Orthonormal ℂ (s.domRestrict columns) := by
    rw [orthonormal_iff_ite]
    intro i j
    have eq : i = j := Subtype.ext ((Set.mem_singleton_iff.mp i.property).trans
      (Set.mem_singleton_iff.mp j.property).symm)
    change ⟪v, v⟫_ℂ = if i = j then 1 else 0
    rw [ite_eq_left eq, inner_self_eq_norm_sq_to_K, show ‖v‖ = 1 from physicalColumn_norm P ρ h]
    norm_num
  obtain ⟨basis, agrees⟩ := orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Operator (2^q) := fun i j => WithLp.ofLp (basis j) i
  have gram : Uᴴ * U = 1 := by
    ext i j : 1
    rw [← OwfCommit.InstrumentDilation.inner_column, Matrix.one_apply]
    exact (orthonormal_iff_ite.mp basis.orthonormal) i j
  refine ⟨⟨U, Matrix.mem_unitaryGroup_iff'.mpr gram⟩, ?_⟩
  funext i
  change WithLp.ofLp (basis (zeroBasis q)) i = physicalColumn P ρ h i
  rw [agrees _ (Set.mem_singleton _)]

open V19InverterWordCertificate V19InverterGateError

/-- The ideal operators of the emitted blocks, in execution order. -/
def blockUnitary {q : ℕ} : List (Block q) → UnitaryAt q
  | [] => 1
  | B :: tail => blockUnitary tail * B.ideal

theorem idealRun_blocks {q : ℕ} (blocks : List (Block q)) (ρ : State (2^q)) :
    idealRun (blocks.map Block.pair) ρ = Quantum.rotate (blockUnitary blocks) ρ := by
  induction blocks generalizing ρ with
  | nil =>
    apply OwfCommit.V19UniformInverter.state_eq
    change ρ.density = (1 : Operator _) * ρ.density * (1 : Operator _)ᴴ
    simp
  | cons B tail ih =>
    have gram : B.ideal.valᴴ * B.ideal.val = 1 := Unitary.coe_star_mul_self B.ideal
    change idealRun (tail.map Block.pair) (evolve (unitaryChannel B.ideal.val gram) ρ) = _
    rw [ih]
    apply OwfCommit.V19UniformInverter.state_eq
    let T := (blockUnitary tail).val
    let U := B.ideal.val
    change T * (unitaryChannel U gram).apply ρ.density * Tᴴ = (T * U) * ρ.density * (T * U)ᴴ
    rw [unitaryChannel_apply, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The pointwise `IdealBasis` obligation for block-certified code follows
from its ideal word's initialized column and the fixed physical layout. -/
theorem blocks_law {n e m : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) (blocks : List (Block (n+1+e)))
    (column : (fun i => (blockUnitary blocks).val i (zeroBasis (n+1+e))) = physicalColumn P ρ h) :
    idealCandidates (blocks.map Block.pair) layout n = V19CHVJointOracle.labels P ρ := by
  unfold idealCandidates
  rw [idealRun_blocks]
  exact unitary_law P ρ h _ column

def columnAtWidth {n e m q : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) (width : n+1+e = q) : Fin (2^q) → ℂ :=
  width ▸ physicalColumn P ρ h

theorem blocks_law_of_width {n e m q : ℕ} (P : Program (Option (Bits n)) m) (ρ : State m)
    (h : V19CHVSourceInput.dimension P m ≤ 2^e) (width : n+1+e = q) (blocks : List (Block q))
    (column : (fun i => (blockUnitary blocks).val i (zeroBasis q)) = columnAtWidth P ρ h width) :
    idealCandidates (blocks.map Block.pair) layout n = V19CHVJointOracle.labels P ρ := by
  subst q
  exact blocks_law P ρ h blocks column

section Pooled

open V19PublicKey V19HeavyPooledInversion

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

/-- Physical initialization and readout of the entire fair pooled program,
including padded choice slots and their abort outcomes. -/
theorem pooled_law (K : V19PooledInverterInstrument.Instruments I f) (n e : ℕ) (y : Bits (d n))
    (h : V19CHVSourceInput.dimension (K.program n y) (K.dim n) ≤ 2^e) :
    (Quantum.basis (physicalOutput (K.program n y) (K.initial n) h)).map (layout.read n (n+1+e)) =
      pooled I f K.readAt n y := by
  rw [physical_law]
  exact congrFun (congrFun K.pooled_law n) y

/-- Pointwise certificate adapter for a genuine selected copy. -/
theorem copy_blocks_law (K : V19PooledInverterInstrument.Instruments I f) (n e : ℕ)
    (c : V19PooledInverterInstrument.Component I f n)
    (j : V19PooledInverterInstrument.Repetition I f n) (y : Bits (d n))
    (h : V19CHVSourceInput.dimension (K.copy n c j y) (K.dim n) ≤ 2^e)
    (blocks : List (Block (n+1+e)))
    (column : (fun i => (blockUnitary blocks).val i (zeroBasis (n+1+e))) =
      physicalColumn (K.copy n c j y) (K.initial n) h) :
    idealCandidates (blocks.map Block.pair) layout n = K.readAt n c j y := by
  change _ = V19CHVJointOracle.labels (K.copy n c j y) (K.initial n)
  exact blocks_law (K.copy n c j y) (K.initial n) h blocks column

end Pooled

section Certificate

open Filter NativeSenderOpening V19NativeCHVCompiler V19PublicKey
open V19PooledInverterSynthesis V19InverterValidExecution

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (J : Interpreter) (reflectionFor : ∀ u : J.Program, Reflection (I := I) (f := f) J u)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ) (u : J.Program) (sign : Bool) (k a : ℕ)

private abbrev native :=
  V19PooledInverterInstrument.native (V19InverterTapeTheorem.family J reflectionFor ideal u sign k a)

/-- Derive the original block certificate's sampled law from an initialized
column comparison to the actual selected program, before any measurement. -/
theorem nativeBlockIdealBasis (S : BlockPrograms I f)
    (reader : ∀ precision, (S.quantum precision).layout = layout)
    (columns : ∀ precision, ∀ᶠ n in atTop, ∀ (x : Bits n) (p : Copy I f n),
      let K := native J reflectionFor ideal u sign k a
      let P := K.copy n p.1 p.2 (f n x)
      ∃ (e : ℕ) (width : n+1+e = S.qubits precision n)
        (h : V19CHVSourceInput.dimension P (K.dim n) ≤ 2^e),
        (fun i => (blockUnitary (S.blocks precision n (f n x) p)).val i (zeroBasis (S.qubits precision n))) =
          columnAtWidth P (K.initial n) h width) :
    S.IdealBasis J reflectionFor ideal u sign k a := by
  intro precision
  filter_upwards [columns precision] with n col
  intro x p
  obtain ⟨e,width,h,column⟩ := col x p
  rw [reader precision]
  change _ = V19CHVJointOracle.labels ((native J reflectionFor ideal u sign k a).copy n p.1 p.2 (f n x)) _
  exact blocks_law_of_width _ _ h width _ column

end Certificate

end
end OwfCommit.V19CandidateDilation
