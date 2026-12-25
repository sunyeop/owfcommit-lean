import V19FreshRootPrefix
import V19RootBankResetReference
import V19RootEstimatorSector

/-! The terminal root estimate uses the finite CMSZ instrument on the
original sender, keeping both work banks as spectators. -/
namespace OwfCommit.V19RootTerminalEstimate

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments SourceRootReadout CompilerTarget
open V19PublicKey V19HeavyWorkspaceSender V19HeavyWorkspaceContinuation
open SourceStopExecution SourceRepairCost V19PublicRepairSchedule
open V19HeavySourceEstimate (value)
open V19HeavyInstalledEstimate (rawValue repeatLaw)
open scoped Classical ENNReal ComplexOrder
noncomputable section

open private OwfCommit.V19SourceGuessEffect.born_scale from V19SourceGuessEffect
open private OwfCommit.V19SourceInstrument.branchOperator_smul from V19SourceInstrument
open private OwfCommit.V19RootEstimatorSector.born_unique from V19RootEstimatorSector
open private OwfCommit.SourceRootReadout.trace_unitReference from SourceRootReadout
open private OwfCommit.V19RootRepairBound.trace_unitReference_mul from V19RootRepairBound
open private OwfCommit.V19RootCoverage.cut from V19RootCoverage

abbrev Label (precision : ℕ) := Option (Fin (2*(V19UniformEstimateCutoff.pairs precision+1)+1))

section Small

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool)

private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev component := V19HeavyInstalledEstimate.component I f n
private abbrev R := V19Abort.rule I.wire f

private def dilation : V19CommonRootReadout.Mode I f C n → V19PhysicalReadout.Dilation C.memory
  | none =>
    let J := InstrumentComposition.sample (PMF.uniformOfFintype Bool) C.memory
    V19InstrumentReflection.gates J (InstrumentDilation.unitary J) true
  | some ⟨i,z⟩ => V19NativeGuessRepair.nativeDilation I f n (R I f) sign h (component I f n i) i
      z.val.1 z.val.2.1 z.val.2.2

/-- Sample the native finite value estimate at the public post-mask
context, with a schedule fixed before any root coins are sampled. -/
def estimateAt (precision : ℕ) (mode : V19CommonRootReadout.Mode I f C n) :
    Instrument (Label precision) C.memory :=
  V19HeavySourceEstimate.estimator (dilation I f C n h sign mode) (V19UniformEstimateCutoff.pairs precision)

theorem total (precision : ℕ) (mode : V19CommonRootReadout.Mode I f C n) (ρ : State C.memory) :
    Quantum.law (estimateAt I f C n h sign precision mode) ρ none = 0 :=
  V19HeavySourceEstimate.estimator_total _ _ _

/-- At a reached native mask the finite estimate has the exact continuation
score for this copy's component, including the native fair guess. -/
theorem unbiased_at (precision : ℕ) (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (seen : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i))
    (ρ : State C.memory) :
    expectation (Quantum.law (estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl)) ρ)
      (value (V19UniformEstimateCutoff.pairs precision)) =
      OpeningHybrid.born (V19GuessEffect.binaryEffect I f n (R I f) sign h (component I f n i) i t mask ctrl) ρ.density := by
  simp only [estimateAt, V19CommonPhysicalRoot.select, dite_eq_left (V19FiniteProofPadding.mem_mask (n := n) seen), dilation]
  rw [V19HeavySourceEstimate.estimator_unbiased, V19NativeGuessRepair.native_compression]

end Small

section Quantitative

variable {m : ℕ} (precision : ℕ) (G : V19PhysicalReadout.Dilation m)
local notation "p" => V19UniformEstimateCutoff.pairs precision
local notation "J" => V19HeavySourceEstimate.estimator G p
local notation "effect" => (G.initᴴ * G.accept * G.init)

private theorem value_raw (e : Label precision) : value p e = 2*rawValue p e-1/2 := by
  unfold rawValue
  ring

private theorem repeat_first (ρ : State m) : (repeatLaw J ρ).map Prod.fst = Quantum.law J ρ := by
  unfold repeatLaw
  rw [PMF.map_bind]
  have same (a : Label precision) : ((Quantum.law J (Quantum.posterior J ρ a)).map (a, ·)).map Prod.fst = PMF.pure a := by
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  simp_rw [same]
  exact PMF.bind_pure _

private theorem repeat_second (ρ : State m) : (repeatLaw J ρ).map Prod.snd =
    (Quantum.law J ρ).bind (fun e => Quantum.law J (Quantum.posterior J ρ e)) := by
  unfold repeatLaw
  simp [PMF.map_bind, PMF.map_comp, Function.comp_def, show (fun x : Label precision => x) = id from rfl, PMF.map_id]

private theorem estimated_born (ρ : State m) :
    expectation ((repeatLaw J ρ).map Prod.snd) (value p) =
      ∑ e, OpeningHybrid.born effect (branchOperator J e ρ.density) := by
  rw [repeat_second, expectation_bind]
  change (∑ e, (Quantum.law J ρ e).toReal * expectation (Quantum.law J (Quantum.posterior J ρ e)) (value p)) = _
  apply Finset.sum_congr rfl
  intro e _
  rw [V19HeavySourceEstimate.estimator_unbiased]
  change _ = OpeningHybrid.born effect (∑ k, (J).kraus e k * ρ.density * ((J).kraus e k)ᴴ)
  rw [← Quantum.posterior_weight (J) ρ e, OwfCommit.V19SourceGuessEffect.born_scale]

/-- A single terminal estimate spends the repeat-estimation allowance on
the score with the estimate label erased, at its original probabilities. -/
theorem terminal_normalized (analysis : V19FiniteGateCompiler.RepeatBound)
    (positive : 0 < precision) (ρ : State m) :
    OpeningHybrid.born effect ρ.density - ∑ e, OpeningHybrid.born effect (branchOperator J e ρ.density) ≤
      terminal precision := by
  let μ := repeatLaw J ρ
  have tail := (analysis G precision positive ρ).trans (V19UniformEstimateCutoff.total precision positive)
  have changed : eventProb μ (fun a => η precision < |value p a.1-value p a.2|) ≤ δ precision := by
    have eq (a : Label precision × Label precision) :
        (η precision < |value p a.1-value p a.2|) = (η precision/2 < |rawValue p a.1-rawValue p a.2|) := by
      rw [value_raw, value_raw, show ∀ x y : ℝ, 2*x-1/2-(2*y-1/2) = 2*(x-y) from fun x y => by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact propext (by constructor <;> intro hh <;> linarith only [hh])
    simp_rw [eq]
    exact tail
  have bound := V19HeavySourceRepairLaw.estimateDifference_le μ (value p) (V19HeavySourceEstimate.value_range p)
    (inv_nonneg.mpr (Nat.cast_nonneg precision)) changed
  change expectation ((repeatLaw J ρ).map Prod.fst) (value p) - _ ≤ _ at bound
  rw [repeat_first, V19HeavySourceEstimate.estimator_unbiased, estimated_born] at bound
  exact bound

private theorem trace_real {m : ℕ} {ρ : Operator m} (hp : ρ.PosSemidef) : ρ.trace = (ρ.trace.re : ℂ) :=
  Complex.ext (by simp) (by simpa using (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)

/-- The same bound on an unnormalized positive branch, charging its
actual trace, including exactly zero for a branch of zero weight. -/
theorem terminal_positive (analysis : V19FiniteGateCompiler.RepeatBound)
    (positive : 0 < precision) (ρ : Operator m) (hp : ρ.PosSemidef) :
    OpeningHybrid.born effect ρ - ∑ e, OpeningHybrid.born effect (branchOperator J e ρ) ≤
      terminal precision * ρ.trace.re := by
  let w := ρ.trace.re
  rcases (Complex.nonneg_iff.mp hp.trace_nonneg).1.eq_or_lt with zero | live
  · have hz : ρ = 0 := hp.trace_eq_zero_iff.mp (by rw [trace_real hp, ← zero, Complex.ofReal_zero])
    simp [hz, branchOperator, OpeningHybrid.born]
  · have hn : 0 < w := live
    let state : State m := ⟨w⁻¹ • ρ, hp.smul (inv_nonneg.mpr hn.le), by
      rw [Matrix.trace_smul, Complex.real_smul, trace_real hp]
      change (↑(w⁻¹) : ℂ) * ↑w = 1
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hn.ne', Complex.ofReal_one]⟩
    have recovered : w • state.density = ρ := by
      change w • (w⁻¹ • ρ) = ρ
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have bound := mul_le_mul_of_nonneg_left (terminal_normalized precision G analysis positive state) hn.le
    rw [mul_sub, Finset.mul_sum, mul_comm w (terminal precision)] at bound
    have a : w * OpeningHybrid.born effect state.density = OpeningHybrid.born effect ρ := by
      exact (OwfCommit.V19SourceGuessEffect.born_scale effect state.density w).trans
        (congrArg (OpeningHybrid.born effect) recovered)
    have b (e : Label precision) : w * OpeningHybrid.born effect (branchOperator J e state.density) =
        OpeningHybrid.born effect (branchOperator J e ρ) :=
      (OwfCommit.V19SourceGuessEffect.born_scale effect (branchOperator J e state.density) w).trans
        (congrArg (OpeningHybrid.born effect) ((OwfCommit.V19SourceInstrument.branchOperator_smul J e w state.density).symm.trans
          (congrArg (branchOperator J e) recovered)))
    simpa only [a,b] using bound

end Quantitative

section Transfer

private theorem born_reduce {m w : ℕ} (L : Layout m w) (E : Operator m) (ρ : Operator L.dim) :
    OpeningHybrid.born (L.extend L E) ρ = OpeningHybrid.born E (L.reduce ρ) := by
  unfold OpeningHybrid.born
  rw [← L.reduce_trace (L.extend L E * ρ), Layout.reduce_left_mul]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool)
  (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)

local notation "comp" => component I f n i
local notation "guess" => V19GuessEffect.guessingInstrument I f n (R I f) sign h comp i t mask ctrl
local notation "effect" => V19GuessEffect.binaryEffect I f n (R I f) sign h comp i t mask ctrl

private theorem effect_lift {w : ℕ} (L : Layout C.memory w) (O : Layout C.output w) (blank : Fin w) :
    V19GuessEffect.binaryEffect (C := circuit C L O blank) I f n (R I f) sign h comp i t mask ctrl =
      L.extend L effect := by
  have herm : (L.extend L effect).IsHermitian := by
    change (L.extend L effect)ᴴ = L.extend L effect
    rw [Layout.extend_adj, (V19GuessEffect.binaryEffect_pos I f n (R I f) sign h comp i t mask ctrl).1.eq]
  refine OwfCommit.V19RootEstimatorSector.born_unique
    (V19GuessEffect.binaryEffect_pos (C := circuit C L O blank) I f n (R I f) sign h comp i t mask ctrl).1 herm ?_
  intro ρ
  exact (V19RootWindowTransport.binaryEffect_reduce I f C L O blank n h comp i sign t mask ctrl ρ).trans
    (born_reduce L effect ρ.density).symm

/-- On the selected mask the actual small estimate is the finite
estimator of this precise native guessing effect. -/
theorem selected_terminal (precision : ℕ) (analysis : V19FiniteGateCompiler.RepeatBound) (positive : 0 < precision)
    (seen : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i))
    (ρ : Operator C.memory) (hp : ρ.PosSemidef) :
    let E := estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl)
    OpeningHybrid.born effect ρ - ∑ e, OpeningHybrid.born effect (branchOperator E e ρ) ≤ terminal precision * ρ.trace.re := by
  let G := V19NativeGuessRepair.nativeDilation I f n (R I f) sign h comp i t mask ctrl
  have bound := terminal_positive precision G analysis positive ρ hp
  have eq : G.initᴴ * G.accept * G.init = effect :=
    V19NativeGuessRepair.native_compression I f n (R I f) sign h comp i t mask ctrl
  rw [eq] at bound
  simpa only [estimateAt, V19CommonPhysicalRoot.select, dite_eq_left (V19FiniteProofPadding.mem_mask (n := n) seen), dilation, G] using bound

variable {w v : ℕ} (L₁ : Layout C.memory w) (O₁ : Layout C.output w) (b₁ : Fin w)
  (L₂ : Layout (circuit C L₁ O₁ b₁).memory v) (O₂ : Layout (circuit C L₁ O₁ b₁).output v) (b₂ : Fin v)

local notation "C₁" => circuit C L₁ O₁ b₁
local notation "C₂" => circuit C₁ L₂ O₂ b₂
local notation "effect₂" => V19GuessEffect.binaryEffect (C := C₂) I f n (R I f) sign h comp i t mask ctrl

/-- Project the reached transcript through both retained sender layers.
This is the exact condition for the finite selector to return a live mode. -/
theorem selected_context
    (seen : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C₂ (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i)) :
    (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i) := by
  have inner := (V19CommonPhysicalRoot.masks_lift C₁ L₂ O₂ b₂ (A I f) n (R I f)
    (OwfCommit.V19RootCoverage.cut I f n i)) ▸ seen
  exact (V19CommonPhysicalRoot.masks_lift C L₁ O₁ b₁ (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i)) ▸ inner

private theorem born_nested (ρ : Operator L₂.dim) :
    OpeningHybrid.born effect₂ ρ = OpeningHybrid.born effect (L₁.reduce (L₂.reduce ρ)) := by
  have large := effect_lift I f C₁ n h sign i t mask ctrl L₂ O₂ b₂
  have middle := effect_lift I f C n h sign i t mask ctrl L₁ O₁ b₁
  calc
    _ = OpeningHybrid.born (V19GuessEffect.binaryEffect (C := C₁) I f n (R I f) sign h comp i t mask ctrl) (L₂.reduce ρ) :=
      (congrArg (OpeningHybrid.born · ρ) large).trans (born_reduce L₂ _ ρ)
    _ = _ := (congrArg (OpeningHybrid.born · (L₂.reduce ρ)) middle).trans (born_reduce L₁ _ _)

/-- Arbitrary positive data with both actual banks retained, and with the
estimate on precisely those registers. The banks may be entangled. -/
theorem nested_born (precision : ℕ) (analysis : V19FiniteGateCompiler.RepeatBound) (positive : 0 < precision)
    (seen : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i))
    (ρ : Operator L₂.dim) (hp : ρ.PosSemidef) :
    let E := estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl)
    OpeningHybrid.born effect₂ ρ - ∑ e, OpeningHybrid.born effect₂
      (branchOperator (instrument L₂ (instrument L₁ E)) e ρ) ≤ terminal precision * ρ.trace.re := by
  let E := estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl)
  have reduced := L₁.reduce_pos (L₂.reduce ρ) (L₂.reduce_pos ρ hp)
  have step := selected_terminal I f C n h sign i t mask ctrl precision analysis positive seen (L₁.reduce (L₂.reduce ρ)) reduced
  change OpeningHybrid.born effect (L₁.reduce (L₂.reduce ρ)) -
    (∑ e, OpeningHybrid.born effect (branchOperator E e (L₁.reduce (L₂.reduce ρ)))) ≤ _ at step
  have after (e : Label precision) : OpeningHybrid.born effect₂
      (branchOperator (instrument L₂ (instrument L₁ E)) e ρ) =
        OpeningHybrid.born effect (branchOperator E e (L₁.reduce (L₂.reduce ρ))) :=
    (born_nested I f C n h sign i t mask ctrl L₁ O₁ b₁ L₂ O₂ b₂ _).trans
      (congrArg (OpeningHybrid.born effect)
        ((congrArg L₁.reduce (reduce_branch L₂ (instrument L₁ E) e ρ)).trans
          (reduce_branch L₁ E e (L₂.reduce ρ))))
  have traces : (L₁.reduce (L₂.reduce ρ)).trace = ρ.trace :=
    (L₁.reduce_trace (L₂.reduce ρ)).trans (L₂.reduce_trace ρ)
  rw [show (L₁.reduce (L₂.reduce ρ)).trace.re = ρ.trace.re from congrArg Complex.re traces] at step
  change OpeningHybrid.born effect₂ ρ - (∑ e, OpeningHybrid.born effect₂
    (branchOperator (instrument L₂ (instrument L₁ E)) e ρ)) ≤ _
  have before := born_nested I f C n h sign i t mask ctrl L₁ O₁ b₁ L₂ O₂ b₂ ρ
  exact (congrArg₂ (· - ·) before (Finset.sum_congr rfl (fun e _ => after e))).le.trans step

/-- The concrete `r=1` checkpoint block bound consumed by `PrefixBounds`.
The supplied field equation identifies the installed estimate's actual
Kraus operations, and no score or state equality is assumed. -/
theorem nested_terminal (precision : ℕ) (analysis : V19FiniteGateCompiler.RepeatBound) (positive : 0 < precision)
    (seen : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i))
    (estimate : Instrument (Label precision) L₂.dim)
    (installed : estimate = instrument L₂ (instrument L₁
      (estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl))))
    (ρ : JointOperator L₂.dim 1) (hp : ρ.PosSemidef) :
    let G := V19GuessEffect.guessingInstrument (C := C₂) I f n (R I f) sign h comp i t mask ctrl
    RecorderRepairCost.success G ρ - ∑ e, RecorderRepairCost.success G (estimate.branch e ρ) ≤
      terminal precision * ρ.trace.re := by
  let σ : Operator L₂.dim := ρ.submatrix (fun j => (j,0)) (fun j => (j,0))
  have matrix : unitReference σ = ρ := by
    ext ⟨a,u⟩ ⟨b,v⟩ : 1
    have hu : u = 0 := Subsingleton.elim _ _
    have hv : v = 0 := Subsingleton.elim _ _
    subst u v
    rfl
  have score (τ : Operator L₂.dim) :
      RecorderRepairCost.success (V19GuessEffect.guessingInstrument (C := C₂) I f n (R I f) sign h comp i t mask ctrl)
        (unitReference τ) = OpeningHybrid.born effect₂ τ := by
    exact (V19NativeGuessRepair.native_score (C := C₂) I f n (R I f) sign h comp i t mask ctrl (unitReference τ)).trans
      (congrArg Complex.re (OwfCommit.V19RootRepairBound.trace_unitReference_mul effect₂ τ))
  dsimp only
  rw [← matrix, installed]
  simp only [unitReference_branch, OwfCommit.SourceRootReadout.trace_unitReference]
  let E := instrument L₂ (instrument L₁
    (estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl)))
  exact (congrArg₂ (· - ·) (score σ) (Finset.sum_congr rfl (fun e _ => score (branchOperator E e σ)))).le.trans
    (nested_born I f C n h sign i t mask ctrl L₁ O₁ b₁ L₂ O₂ b₂ precision analysis positive seen σ (hp.submatrix _))

omit i in
/-- Public component and repetition selection give the same native guess
as the installed estimator's copy decoder. -/
theorem component_terminal (c : Fin ((A I f).componentsPred n+1)) (j : Fin ((A I f).repetitionsPred n+1))
    (precision : ℕ) (analysis : V19FiniteGateCompiler.RepeatBound) (positive : 0 < precision) :
    let i := V19MarkedDecomposition.componentCopies (A I f) n c j
    ∀ (_seen : (t,mask,ctrl) ∈ V19CommonPhysicalRoot.masks C₂ (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i))
      (estimate : Instrument (Label precision) L₂.dim),
      estimate = instrument L₂ (instrument L₁
        (estimateAt I f C n h sign precision (V19CommonPhysicalRoot.select I f C n i t mask ctrl))) →
      ∀ ρ : JointOperator L₂.dim 1, ρ.PosSemidef →
        let G := V19GuessEffect.guessingInstrument (C := C₂) I f n (R I f) sign h c i t mask ctrl
        RecorderRepairCost.success G ρ - ∑ e, RecorderRepairCost.success G (estimate.branch e ρ) ≤
          terminal precision * ρ.trace.re := by
  dsimp only
  intro seen estimate installed ρ hp
  let i := V19MarkedDecomposition.componentCopies (A I f) n c j
  have chosen : component I f n i = c := V19HeavyInstalledEstimate.component_scheduled I f n c j
  have bound := nested_terminal I f C n h sign i t mask ctrl L₁ O₁ b₁ L₂ O₂ b₂ precision analysis positive
    (selected_context I f C n i t mask ctrl L₁ O₁ b₁ L₂ O₂ b₂ seen) estimate installed ρ hp
  dsimp only at bound
  simpa only [chosen] using bound

end Transfer
end
end OwfCommit.V19RootTerminalEstimate
