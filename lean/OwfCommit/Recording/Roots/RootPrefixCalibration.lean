import OwfCommit.Recording.Roots.FreshRootPrefix
import OwfCommit.Recording.Roots.RootWindowTransport
import OwfCommit.Recording.Estimates.UniformEstimateActive

/-! The root analysis uses original-weight branches. Partial tracing the
spectators and dividing by a positive branch mass commute with the tested
scores, including the score after the physical conditional repair. -/
namespace OwfCommit.RootPrefixCalibration

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open SourceRootReadout PublicHashKey HeavyWorkspaceSender RetainedWorkspace CompilerTarget
open RecorderMarginals
open scoped Classical ComplexOrder ENNReal
noncomputable section

open private OwfCommit.SourceRootReadout.trace_unitReference OwfCommit.SourceRootReadout.trace_extended_mul
  from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.RecorderRepairCost.zero_of_trace_zero OwfCommit.RecorderRepairCost.prefixBlock_pos
  from OwfCommit.Recording.RecorderRepairCost
open private OwfCommit.GroupedRepair.prob from OwfCommit.Recording.GroupedRepair
open private OwfCommit.FreshRootProgram.projector_lift OwfCommit.FreshRootProgram.readLift
  OwfCommit.FreshRootProgram.restrict OwfCommit.FreshRootProgram.restrict_extend from OwfCommit.Recording.Roots.FreshRootProgram

section Normalization

variable {d r : ℕ}

theorem reduced_trace (ρ : JointOperator d r) : (reduced ρ).trace = ρ.trace := by
  unfold reduced
  rw [Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm (f := fun (u : Fin r) (k : Fin d) => ρ (k,u) (k,u))

def normalize (ρ : Operator d) (pos : ρ.PosSemidef) (positive : 0 < ρ.trace.re) : State d where
  density := ρ.trace.re⁻¹ • ρ
  positive := pos.smul (inv_nonneg.mpr positive.le)
  normalized := by
    have real : ρ.trace = (ρ.trace.re : ℂ) := Complex.ext rfl
      ((Complex.nonneg_iff.mp pos.trace_nonneg).2.symm)
    rw [Matrix.trace_smul,Complex.real_smul]
    change ((ρ.trace.re⁻¹ : ℝ) : ℂ) * ρ.trace = 1
    conv_lhs => arg 2; rw [real]
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ positive.ne',Complex.ofReal_one]

theorem normalize_weight (ρ : Operator d) (pos : ρ.PosSemidef) (positive : 0 < ρ.trace.re) :
    ρ.trace.re • (normalize ρ pos positive).density = ρ := by
  change ρ.trace.re • (ρ.trace.re⁻¹ • ρ) = ρ
  rw [← mul_smul,mul_inv_cancel₀ positive.ne',one_smul]

private theorem born_smul (B ρ : Operator d) (a : ℝ) :
    OpeningHybrid.born B (a • ρ) = a * OpeningHybrid.born B ρ := by
  simp only [OpeningHybrid.born,Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem binary_transport {m w : ℕ} (L : Layout m w) (E : Operator L.dim) (B : Operator m)
    (scores : ∀ σ : State L.dim, OpeningHybrid.born E σ.density = OpeningHybrid.born B (L.reduce σ.density))
    (ρ : Operator L.dim) (pos : ρ.PosSemidef) : OpeningHybrid.born E ρ = OpeningHybrid.born B (L.reduce ρ) := by
  by_cases mass : 0 < ρ.trace.re
  · let σ := normalize ρ pos mass
    have weight := normalize_weight ρ pos mass
    change ρ.trace.re • σ.density = ρ at weight
    have equation := congrArg ((ρ.trace.re) * ·) (scores σ)
    rw [← born_smul,← born_smul,← L.reduce_smul,weight] at equation
    exact equation
  · have real := (Complex.nonneg_iff.mp pos.trace_nonneg)
    have trace : ρ.trace = 0 := Complex.ext (by simpa only [Complex.zero_re] using le_antisymm (le_of_not_gt mass) real.1)
      (by simpa only [Complex.zero_im] using real.2.symm)
    have zero := pos.trace_eq_zero_iff.mp trace
    rw [zero]
    have reduceZero : L.reduce 0 = 0 := by ext a b : 1; simp [Layout.reduce]
    simp [reduceZero,OpeningHybrid.born]

theorem success_smul (G : Instrument Bool d) (ρ : JointOperator d r) (a : ℝ) :
    RecorderRepairCost.success G (a • ρ) = a * RecorderRepairCost.success G ρ := by
  simp only [RecorderRepairCost.success,InstrumentComposition.branch_smul,Matrix.trace_smul,
    Complex.real_smul,Complex.re_ofReal_mul]

theorem grouped_smul {C Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y] [DecidableEq Y]
    {P : C → Plan Ω E Y d} (G : RecorderRepairCost.Program P) (S : C → Ω → Finset Y)
    (c : C) (ω : Ω) (ρ : JointOperator d r) (a : ℝ) :
    RecorderRepairCost.groupedSuccess G S c ω (a • ρ) = a * RecorderRepairCost.groupedSuccess G S c ω ρ := by
  unfold RecorderRepairCost.groupedSuccess GroupedRepair.score GroupedRepair.repaired
  simp only [InstrumentComposition.branch_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul,
    OwfCommit.GroupedRepair.prob, Finset.mul_sum]

theorem branchOperator_pos {A : Type} [Fintype A] (J : Instrument A d) (x : A) {ρ : Operator d}
    (pos : ρ.PosSemidef) : (branchOperator J x ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => pos.mul_mul_conjTranspose_same (J.kraus x j)

theorem branchOperator_smul {A : Type} [Fintype A] (J : Instrument A d) (x : A) (ρ : Operator d) (a : ℝ) :
    branchOperator J x (a • ρ) = a • branchOperator J x ρ := by
  unfold branchOperator
  simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

end Normalization

section NativeScore

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d) (n : ℕ)
private abbrev S := ProtocolGrid.schedule I.wire f
private abbrev R := ExchangeGrammar.rule I.wire f
variable (normal : (S I f).normal n = true) (sign : Bool)
  (component : Fin ((S I f).componentsPred n+1)) (i : Fin ((S I f).copies.count n))
  (C : Circuit) (t : Transcript) (mask : Message) (ctrl : C.Control)

def effect : Operator C.memory := GuessEffect.binaryEffect I f n (R I f) sign normal component i t mask ctrl
def guess : Instrument Bool C.memory := GuessEffect.guessingInstrument I f n (R I f) sign normal component i t mask ctrl

/-- Express the exact guessing score of the native program on a whole
prefix operator, with its normalization and coherences intact. -/
theorem native_score {r : ℕ} (ρ : JointOperator C.memory r) :
    RecorderRepairCost.success (guess I f n normal sign component i C t mask ctrl) ρ =
      OpeningHybrid.born (effect I f n normal sign component i C t mask ctrl) (reduced ρ) := by
  unfold guess effect OpeningHybrid.born
  rw [NativeGuessRepair.native_score, OwfCommit.SourceRootReadout.trace_extended_mul]

variable {w : ℕ} (L : Layout C.memory w) (O : Layout C.output w) (blank : Fin w)

theorem binaryEffect_reduce (ρ : Operator L.dim) (pos : ρ.PosSemidef) :
    OpeningHybrid.born (effect I f n normal sign component i (circuit C L O blank) t mask ctrl) ρ =
      OpeningHybrid.born (effect I f n normal sign component i C t mask ctrl) (L.reduce ρ) :=
  binary_transport L _ _ (RootWindowTransport.binaryEffect_reduce I f C L O blank n normal component i sign t mask ctrl) ρ pos

theorem native_score_lift (ρ : Operator L.dim) (pos : ρ.PosSemidef) :
    RecorderRepairCost.success (guess I f n normal sign component i (circuit C L O blank) t mask ctrl) (unitReference ρ) =
      OpeningHybrid.born (effect I f n normal sign component i C t mask ctrl) (L.reduce ρ) := by
  have h : reduced (unitReference ρ) = ρ := by
    ext a b : 1
    simp [reduced,unitReference]
  exact (native_score I f n normal sign component i (circuit C L O blank) t mask ctrl (unitReference ρ)).trans
    ((congrArg (OpeningHybrid.born _) h).trans (binaryEffect_reduce I f n normal sign component i C t mask ctrl L O blank ρ pos))

end NativeScore

section Operations

variable {m : ℕ}

def repairedOperator {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (fix : Operator m → Instrument Unit m)
    (y : Y) (ρ : Operator m) : Operator m :=
  branchOperator (fix (GroupedRepair.projector U read y)) () (branchOperator (GroupedRepair.measure U read) y ρ)

theorem repairedOperator_pos {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (fix : Operator m → Instrument Unit m)
    (y : Y) {ρ : Operator m} (pos : ρ.PosSemidef) : (repairedOperator U read fix y ρ).PosSemidef :=
  branchOperator_pos _ _ (branchOperator_pos _ _ pos)

theorem repairedOperator_smul {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (fix : Operator m → Instrument Unit m)
    (y : Y) (ρ : Operator m) (a : ℝ) : repairedOperator U read fix y (a • ρ) = a • repairedOperator U read fix y ρ := by
  unfold repairedOperator
  rw [branchOperator_smul,branchOperator_smul]

theorem repaired_unit {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (fix : Operator m → Instrument Unit m)
    (y : Y) (ρ : Operator m) : GroupedRepair.repaired U read fix y (unitReference ρ) =
      unitReference (repairedOperator U read fix y ρ) := by
  simp only [GroupedRepair.repaired,repairedOperator,unitReference_branch]

variable {w : ℕ} (L : Layout m w) (blank : Fin w)

theorem measure_reduce {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (y : Y) (ρ : Operator L.dim) :
    L.reduce (branchOperator (GroupedRepair.measure (HeavyWorkspaceReflection.unitary L U)
      (OwfCommit.FreshRootProgram.readLift L read)) y ρ) =
      branchOperator (GroupedRepair.measure U read) y (L.reduce ρ) := by
  unfold branchOperator
  change L.reduce (∑ _ : Fin 1,
    (GroupedRepair.projector (HeavyWorkspaceReflection.unitary L U) (OwfCommit.FreshRootProgram.readLift L read) y) * ρ *
      (GroupedRepair.projector (HeavyWorkspaceReflection.unitary L U) (OwfCommit.FreshRootProgram.readLift L read) y)ᴴ) = _
  simp only [Fintype.sum_unique,OwfCommit.FreshRootProgram.projector_lift,Layout.reduce_conjugate]
  change _ = ∑ _ : Fin 1, _
  rw [Fintype.sum_unique]
  rfl

theorem repaired_reduce {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin m) ℂ) (read : Fin m → Y) (fix : Operator m → Instrument Unit m)
    (y : Y) (ρ : Operator L.dim) :
    L.reduce (repairedOperator (HeavyWorkspaceReflection.unitary L U)
      (OwfCommit.FreshRootProgram.readLift L read)
      (fun M => instrument L (fix (OwfCommit.FreshRootProgram.restrict L blank M))) y ρ) =
      repairedOperator U read fix y (L.reduce ρ) := by
  rw [repairedOperator,reduce_branch,OwfCommit.FreshRootProgram.projector_lift,
    OwfCommit.FreshRootProgram.restrict_extend,measure_reduce]
  rfl

end Operations

section Calibrate

variable {d m r T W : ℕ}
variable {C Ω E Y : Type} [Fintype C] [Fintype Ω] [Fintype E] [Fintype Y] [DecidableEq Y]
  {P : C → Plan Ω E Y d} (G : RecorderRepairCost.Program P) (S : C → Ω → Finset Y)
  (Q : Checkpoints C T d r)

theorem unit_reduce (ρ : Operator d) : reduced (unitReference ρ) = ρ := by
  ext a b : 1
  simp [reduced,unitReference]

private theorem restore_rate {mass before after rate : ℝ} (pos : 0 < mass)
    (bound : mass⁻¹*before - mass⁻¹*after ≤ rate) : before - after ≤ rate*mass := by
  have h := mul_le_mul_of_nonneg_left bound pos.le
  rwa [mul_sub,← mul_assoc,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul,one_mul,mul_comm mass rate] at h

omit [Fintype C] in
theorem activeCycle (project : Ω → JointOperator d r → Operator m)
    (score groupScore : C → Ω → Operator m → ℝ)
    (pos : ∀ ω ρ, Matrix.PosSemidef ρ → (project ω ρ).PosSemidef)
    (trace : ∀ ω ρ, (project ω ρ).trace = ρ.trace)
    (scale : ∀ ω ρ (a : ℝ), project ω (a • ρ) = a • project ω ρ)
    (before : ∀ c ω ρ, ρ.PosSemidef → RecorderRepairCost.success (G.guess c ω) ρ = score c ω (project ω ρ))
    (grouped : ∀ c ω ρ, ρ.PosSemidef → RecorderRepairCost.groupedSuccess G S c ω ρ = groupScore c ω (project ω ρ))
    (cycleRate : C → Ω → ℝ)
    (cycle : ∀ c ω (σ : State m), score c ω σ.density - groupScore c ω σ.density ≤ cycleRate c ω)
    (c : C) (ω : Ω) (ρ : JointOperator d r) (hp : ρ.PosSemidef) (mass : 0 < ρ.trace.re) :
    RecorderRepairCost.success (G.guess c ω) ρ - RecorderRepairCost.groupedSuccess G S c ω ρ ≤
      cycleRate c ω * ρ.trace.re := by
  let a := ρ.trace.re
  let small := project ω ρ
  have smallPos := pos ω ρ hp
  have tr : small.trace = ρ.trace := trace ω ρ
  let σ := normalize small smallPos (by rwa [tr])
  let wide := a⁻¹ • ρ
  have widePos : wide.PosSemidef := hp.smul (inv_nonneg.mpr mass.le)
  have normalized : project ω wide = σ.density := by
    change project ω (a⁻¹ • ρ) = small.trace.re⁻¹ • small
    rw [scale,tr]
  have localBound := cycle c ω σ
  rw [← normalized,← before c ω wide widePos,← grouped c ω wide widePos] at localBound
  simp only [wide,success_smul,grouped_smul] at localBound
  exact restore_rate mass localBound

/-- Turn normalized bounds on the active marginal into the prefix hypotheses
of the public recorder theorem. Equations transport the actual grouped and
final scoring operations. They may depend on the chosen mask and root context. -/
def ofActive (project : Ω → JointOperator d r → Operator m)
    (score groupScore finalScore : C → Ω → Operator m → ℝ)
    (pos : ∀ ω ρ, Matrix.PosSemidef ρ → (project ω ρ).PosSemidef)
    (trace : ∀ ω ρ, (project ω ρ).trace = ρ.trace)
    (scale : ∀ ω ρ (a : ℝ), project ω (a • ρ) = a • project ω ρ)
    (before : ∀ c ω ρ, ρ.PosSemidef → RecorderRepairCost.success (G.guess c ω) ρ = score c ω (project ω ρ))
    (grouped : ∀ c ω ρ, ρ.PosSemidef → RecorderRepairCost.groupedSuccess G S c ω ρ = groupScore c ω (project ω ρ))
    (final : ∀ c ω ρ, ρ.PosSemidef → (∑ e : E, RecorderRepairCost.success (G.guess c ω) (((P c).estimate ω).branch e ρ)) =
      finalScore c ω (project ω ρ))
    (cycleRate finalRate : C → Ω → ℝ) (nonneg : ∀ c ω, 0 ≤ cycleRate c ω)
    (cycle : ∀ c ω (σ : State m), score c ω σ.density - groupScore c ω σ.density ≤ cycleRate c ω)
    (terminal : ∀ c ω (σ : State m), score c ω σ.density - finalScore c ω σ.density ≤ finalRate c ω) :
    RecorderRepairCost.PrefixBounds Q G S W where
  cycleRate := cycleRate
  finalRate := finalRate
  cycleRate_nonneg := nonneg
  cmsz := by
    intro j t c ω h ρ mass
    have hp : ρ.PosSemidef := OwfCommit.RecorderRepairCost.prefixBlock_pos Q P j.val t c ω h
    exact activeCycle G S project score groupScore pos trace scale before grouped cycleRate cycle c ω ρ hp mass
  estimate := by
    intro j t c ω h ρ mass
    let a := ρ.trace.re
    let small := project ω ρ
    have hp : ρ.PosSemidef := OwfCommit.RecorderRepairCost.prefixBlock_pos Q P j.val t c ω h
    have smallPos := pos ω ρ hp
    have tr : small.trace = ρ.trace := trace ω ρ
    let σ := normalize small smallPos (by rwa [tr])
    let wide := a⁻¹ • ρ
    have widePos : wide.PosSemidef := hp.smul (inv_nonneg.mpr mass.le)
    have normalized : project ω wide = σ.density := by
      change project ω (a⁻¹ • ρ) = small.trace.re⁻¹ • small
      rw [scale,tr]
    have localBound := terminal c ω σ
    rw [← normalized,← before c ω wide widePos,← final c ω wide widePos] at localBound
    simp only [wide,InstrumentComposition.branch_smul,success_smul,← Finset.mul_sum] at localBound
    exact restore_rate mass localBound

end Calibrate

end
end OwfCommit.RootPrefixCalibration
