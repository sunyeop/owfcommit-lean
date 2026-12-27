import OwfCommit.Extraction.CHV.JointOutput
import OwfCommit.Recording.Roots.RootPrefixCalibration
import OwfCommit.Binding.TriangularPairs

/-! Few descendants of a fixed stopping transcript contain two specified
full labels. The sender can keep any measured state across this cut. -/
namespace OwfCommit.ExtractionBoundDescendants

open InteractiveHashing NativeIHSource CausalIH TriangularPairs CHVQueryExecution
open scoped Classical ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open private OwfCommit.CHVQueryExecution.completeTranscript from OwfCommit.Extraction.CHV.QueryExecution

/-- Remove precisely the pivots already consumed at the stopping node. -/
def suffix (β k : ℕ) : (α : ℕ) → Bits (k + (β + α)) → Bits (k + β)
  | 0, x => x
  | α+1, x => suffix β k α (Fin.tail x)

theorem suffix_lookup {α β k : ℕ} (p : PublicTranscript α (k+β))
    (τ : PublicTranscript β k) (z : Bits k) :
    suffix β k α (lookup (appendTail β k α p τ) z) = lookup τ z := by
  induction α with
  | zero => rfl
  | succ α ih =>
    rcases p with ⟨⟨h,b⟩,p⟩
    simp only [appendTail,lookup,suffix,Fin.tail_cons,ih]

private theorem tail_hits {α β k : ℕ} (p : PublicTranscript α (k+β))
    (τ : PublicTranscript β k) {x y : Bits (k+(β+α))} (hne : x ≠ y)
    (hits : compatible (appendTail β k α p τ) x ∧ compatible (appendTail β k α p τ) y) :
    suffix β k α x ≠ suffix β k α y ∧
    compatible τ (suffix β k α x) ∧ compatible τ (suffix β k α y) := by
  obtain ⟨u,rfl⟩ := (compatible_iff_lookup _ _).mp hits.1
  obtain ⟨v,rfl⟩ := (compatible_iff_lookup _ _).mp hits.2
  rw [suffix_lookup,suffix_lookup]
  exact ⟨fun e => hne (congrArg _ (lookup_injective τ e)), honest_lookup _ _, honest_lookup _ _⟩

/-- A conditional form of the fixed-pair estimate for full labels, including
labels that cannot occur at this prefix. Only the fresh rows are averaged. -/
theorem adaptive_pair_after_prefix {α β k m : ℕ} (rounds : β + α = m)
    (p : PublicTranscript α (k+β)) {X : Type} (S : Sender X) (s : X)
    {x y : Bits (k+m)} (hne : x ≠ y) :
    expect (S.run β k α s) (score (fun τ =>
      pairReward x y (OwfCommit.CHVQueryExecution.completeTranscript rounds
        (appendTail β k α p τ)))) ≤ ((2 : ℝ≥0∞)⁻¹)^β := by
  subst m
  let u := suffix β k α x
  let v := suffix β k α y
  by_cases hv : u = v
  · apply expect_le_const
    rintro (_ | ⟨τ,s'⟩)
    · exact zero_le
    have fail := fun h => (tail_hits p τ hne h).1 hv
    change pairReward x y (appendTail β k α p τ) ≤ _
    rw [pairReward, ite_eq_right fail]
    exact zero_le
  · refine le_trans ?_ (adaptive_pair S α s hv)
    apply expect_mono
    rintro (_ | ⟨τ,s'⟩)
    · exact le_rfl
    change pairReward x y (appendTail β k α p τ) ≤ pairReward u v τ
    unfold pairReward
    split
    next both => rw [ite_eq_left (tail_hits p τ hne both).2]
    next => exact zero_le

section JointOutput

open CHVRelationGame ProverInstruments PublicHashKey OperationalPooledCHV

variable {m k d seeds fingerprints indices sites estimates u padded T : ℕ} {Θ S : Type}

/-- The two labels actually returned by the native joint output equal
the ordered labels specified before the fresh rows. -/
def reports (index : Fin indices ≃ Bits k) (x y : Bits (k+m))
    (r : Option (Report (Θ := Θ) (m := m) (k := k) (indices := indices)
      (seeds := seeds) (fingerprints := fingerprints) (d := d))) : Bool :=
  (encode index r).any fun pair => decide (pair.1.1 = x ∧ pair.2.1 = y)

private theorem reports_le (index : Fin indices ≃ Bits k) (x y : Bits (k+m))
    (r : Report (Θ := Θ) (m := m) (k := k) (indices := indices)
      (seeds := seeds) (fingerprints := fingerprints) (d := d)) :
    (if reports index x y (some r) then 1 else 0) ≤ pairReward x y r.transcript := by
  split
  next h =>
    rcases r with ⟨θ,τ,_ | a,_ | ⟨b,obs⟩⟩ <;> try contradiction
    by_cases valid : (a.valid && b.valid) = true
    · simp only [reports,encode,ite_eq_left valid,Option.any_some,decide_eq_true_eq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact le_of_eq (ite_eq_left (show compatible τ (lookupIndex index τ a.index) ∧
        compatible τ (lookupIndex index τ b.index) from ⟨honest_lookup _ _, honest_lookup _ _⟩)).symm
    · simp [reports,encode,valid] at h
  next => exact zero_le

private theorem ready_le [Nonempty (Fin seeds)]
    (P : NativeIHSource.Program Θ S u m k T sites padded d estimates seeds indices fingerprints)
    (control : P.Control) (τ : PublicTranscript m k)
    (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) P.format control.1) (x y : Bits (k+m)) :
    expect (NativePairReadout.readReady P control τ B)
      (fun r => if reports P.index x y r then 1 else 0) ≤ pairReward x y τ := by
  unfold NativePairReadout.readReady
  dsimp only
  rw [expect_map]
  apply expect_le_const
  rintro (_ | ⟨first,last⟩)
  · exact zero_le
  · exact reports_le _ _ _ _

open private OwfCommit.CHVOutputOracle.Control OwfCommit.CHVOutputOracle.Memory
  from OwfCommit.Extraction.CHV.OutputOracle
attribute [local irreducible] ProtocolGrid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))
  (control : OwfCommit.CHVOutputOracle.Control (contexts := contexts) X)
  (memory : OwfCommit.CHVOutputOracle.Memory X c)

local notation "N₀" => X.recorder.circuit
local notation "P₀" => OperationalPooledCHV.program X c j context
local notation "valid₀" => ((ExchangeGrammar.rule I.wire f).valid n)
local notation "m₀" => (TreeSourceExtraction.pivots n (D n))
local notation "k₀" => (ThresholdParameters.output n 0)

local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (D n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (D n) b; positivity⟩⟩

/-- The conditional bound applies to the actual terminal joint call
for every reached control and input state. No postselection on success
or on the last measurement is needed. -/
theorem selectedFinish_bound {α β : ℕ} (rounds : β + α = m₀)
    (p : PublicTranscript α (k₀+β)) (q : CHVWireOracle.Coordinate N₀)
    (ρ : State (N₀).memory) {x y : Bits (k₀+m₀)} (hne : x ≠ y) :
    ((CHVJointOracle.labels (selectedFinish X c j context control rounds memory (some (p,q))) ρ).map
      (reports (P₀).index x y)) true ≤ ((2 : ℝ≥0∞)⁻¹)^β := by
  rw [← expect_indicator, selectedFinish_law, expect_bind]
  refine le_trans ?_ (adaptive_pair_after_prefix rounds p
    (wireSender N₀ valid₀ (CHVWireOracle.selectedOffset X c j control.2)) (q.1,q.2,ρ) hne)
  apply expect_mono
  rintro (_ | ⟨τ,t,c',σ⟩)
  · rw [expect_pure]
    exact le_rfl
  · dsimp only [score]
    rw [expect_bind]
    apply expect_le_const
    rintro (_ | B)
    · rw [expect_pure]
      exact zero_le
    · exact ready_le P₀ control _ B x y

/-- Real-valued version at an arbitrary live stop of the selected game. -/
theorem pairedAtStop_bound (a : Fin (m₀+1)) (p : PublicTranscript a.val (k₀+(m₀-a.val)))
    (q : CHVWireOracle.Coordinate N₀) (ρ : State (N₀).memory)
    {x y : Bits (k₀+m₀)} (hne : x ≠ y) :
    (((CHVJointOracle.labels (CHVQueryStrategy.pairedAtStop X c j context
      control memory (some ⟨a,p,q⟩)) ρ).map (reports (P₀).index x y)) true).toReal ≤
        ((2 : ℝ)⁻¹)^(m₀-a.val) := by
  have h := selectedFinish_bound X c j context control memory
    (Nat.sub_add_cancel (Nat.le_of_lt_succ a.isLt)) p q ρ hne
  have hr := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
  rw [CHVQueryStrategy.pairedAtStop]
  exact hr

end JointOutput

section Common

open Matrix ClassicalInteraction ProverInstruments SourceRootReadout
open CHVJointOutput CHVBlockwise CHVTerminalTrace
open CHVSetupBound CHVPhysicalTarget RootPrefixCalibration
open PublicHashKey OperationalPooledCHV CHVPrefixExecution
open scoped ComplexOrder
open private OwfCommit.CHVTerminalTrace.law_trace_real from OwfCommit.Extraction.CHV.TerminalTrace
open private OwfCommit.CHVLeafScore.branchOperator_effect from OwfCommit.Extraction.CHV.LeafScore
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout

private theorem score_sector {S : Type} [Fintype S] [DecidableEq S] {d : S → ℕ}
    {g : ℕ} (idx : Fin g ≃ Σ s, Fin (d s)) (E : ∀ s, Operator (d s)) (ρ : Operator g) :
    (join idx E * ρ).trace = ∑ s, (E s * sector idx ρ s).trace := by
  rw [← score_join]
  apply Finset.sum_congr rfl
  intro i _
  change (join idx E * ρ) i i = (join idx E * join idx (sector idx ρ)) i i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨⟨s,i⟩,rfl⟩ := idx.symm.surjective i
  obtain ⟨⟨t,j⟩,rfl⟩ := idx.symm.surjective j
  by_cases same : s = t
  · subst t
    simp only [join,sector,Matrix.submatrix_apply,Equiv.apply_symm_apply,blockDiagonal'_apply_eq]
  · simp only [join,Matrix.submatrix_apply,Equiv.apply_symm_apply,blockDiagonal'_apply_ne _ _ _ same,zero_mul]

private theorem directSum_le {S R : Type} [Fintype S] [DecidableEq S] {d : S → ℕ}
    {g : ℕ} (idx : Fin g ≃ Σ s, Fin (d s)) (M : ∀ s, Measurement R (d s))
    (accept : R → Bool) (B : ℝ)
    (bound : ∀ s, ∀ ρ : Operator (d s), ρ.PosSemidef →
      ((M s).coarse accept * ρ).trace.re ≤ B * ρ.trace.re)
    (ρ : Operator g) (pos : ρ.PosSemidef) :
    ((Measurement.directSum idx M).coarse accept * ρ).trace.re ≤ B * ρ.trace.re := by
  have decomp := score_sector idx (fun s => (1 : Operator (d s))) ρ
  simp only [join_one,Matrix.one_mul] at decomp
  rw [Measurement.coarse_directSum, score_sector, decomp, Complex.re_sum,
    Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun s _ => bound s _ (pos.submatrix _))

private theorem fromProgram_le {R : Type} {d : ℕ} (P : HeavyParentInstrument.Program R d)
    (accept : R → Bool) (B : ℝ)
    (bound : ∀ σ : State d, (((CHVJointOracle.labels P σ).map accept) true).toReal ≤ B)
    (ρ : Operator d) (pos : ρ.PosSemidef) :
    ((Measurement.fromProgram P).coarse accept * ρ).trace.re ≤ B * ρ.trace.re := by
  rw [Measurement.coarse_fromProgram]
  rcases (Complex.nonneg_iff.mp pos.trace_nonneg).1.eq_or_lt with hz | h
  · have hzero : ρ = 0 := pos.trace_eq_zero_iff.mp
      (Complex.ext hz.symm (Complex.nonneg_iff.mp pos.trace_nonneg).2.symm)
    simp [hzero]
  · have le := bound (normalize ρ pos h)
    rw [← law_readGood, OwfCommit.CHVTerminalTrace.law_trace_real, unitReference_branch,
      OwfCommit.SourceRootReadout.trace_unitReference, OwfCommit.CHVLeafScore.branchOperator_effect] at le
    rw [← normalize_weight ρ pos h] at ⊢
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Complex.smul_re,
      Complex.smul_re, (normalize ρ pos h).normalized, Complex.one_re]
    simpa only [smul_eq_mul,mul_one,mul_comm B] using mul_le_mul_of_nonneg_left le h.le

open private OwfCommit.CHVJointOutput.setupOutput from OwfCommit.Extraction.CHV.JointOutput
open private OwfCommit.CHVSetupBound.LiveSetup OwfCommit.CHVSetupBound.dimensionAt
  from OwfCommit.Extraction.CHV.SetupBound
open CHVGlobalPadding
attribute [local instance] nodeFintype
attribute [local irreducible] ProtocolGrid.schedule

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily D}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cut : Fin (TreeSourceExtraction.pivots n (D n)+1))
  {contexts : ℕ} (context : PMF (Fin contexts)) (i : Fin contexts) (H : Transcript)

/-- Dimension of the common sender's density operator. -/
abbrev registerSize {d : ℕ} (_ : State d) := d

local notation "P₀" => OperationalPooledCHV.program X c j context
local notation "q₀" => TreeSourceExtraction.labelWidth n (D n)
local notation "β₀" => (TreeSourceExtraction.pivots n (D n)-cut.val)
local notation "setup₀" => OwfCommit.CHVJointOutput.setupOutput X c j cut context i H

private theorem setup_le {x y : Bits q₀} (hne : x ≠ y)
    (s : Option (OwfCommit.CHVSetupBound.LiveSetup X c)) :
    ∀ ρ : Operator (OwfCommit.CHVSetupBound.dimensionAt X c j cut s), ρ.PosSemidef →
      ((setup₀ s).coarse (reports (P₀).index x y) * ρ).trace.re ≤ ((2 : ℝ)⁻¹)^β₀ * ρ.trace.re := by
  rcases s with _ | ⟨pick,ctrl,memory⟩
  · rw [OwfCommit.CHVJointOutput.setupOutput]
    intro ρ pos
    simp only [Measurement.coarse,Measurement.fromProgram,HeavyParentInstrument.Program.pure,
      reports,CHVRelationGame.encode,Option.any_none,Bool.false_eq_true,↓reduceIte,
      Finset.sum_const_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp pos.trace_nonneg).1
  · rw [OwfCommit.CHVJointOutput.setupOutput]
    apply directSum_le
    intro bank
    unfold pairedOutput CHVCutTerminal.stop
    cases CHVStoppedHistory.decode (selectedRows X c j pick) bank H with
    | none =>
      rw [Option.map_none,CHVQueryStrategy.pairedAtStop]
      intro ρ pos
      simp only [Measurement.coarse,Measurement.fromProgram,HeavyParentInstrument.Program.pure,
        reports,CHVRelationGame.encode,Option.any_none,Bool.false_eq_true,↓reduceIte,
        Finset.sum_const_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
      exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp pos.trace_nonneg).1
    | some p =>
      apply fromProgram_le
      intro σ
      exact pairedAtStop_bound X c j context (i,pick) memory cut p.1 p.2 σ hne

/-- The common sender's joint endpoint measurement obeys the same
fixed-pair bound on every subnormalized state. Coherence between setup
paths or between histories in the bank does not change the bound. -/
theorem terminalOutput_bound {x y : Bits q₀} (hne : x ≠ y)
    (ρ : Operator (registerSize (selectedState X c j cut))) (pos : ρ.PosSemidef) :
    ((terminalOutput X c j cut context i H).coarse (reports (P₀).index x y) * ρ).trace.re ≤
      ((2 : ℝ)⁻¹)^β₀ * ρ.trace.re := by
  unfold terminalOutput
  apply directSum_le _ _ _ _ _ ρ pos
  intro path
  exact setup_le X c j cut context i H hne _

open scoped MatrixOrder in
private theorem score_mono {R : Type} {d : ℕ} (M : Measurement R d) (ρ : Operator d)
    (pos : ρ.PosSemidef) {s t : R → Bool} (le : ∀ r, s r = true → t r = true) :
    (M.coarse s * ρ).trace.re ≤ (M.coarse t * ρ).trace.re := by
  simp only [Measurement.coarse,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_le_sum
  intro o _
  by_cases h : s (M.report o) = true
  · rw [ite_eq_left h,ite_eq_left (le _ h)]
  rw [ite_eq_right h,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
  split
  · have root : (CFC.sqrt (M.effect o))ᴴ * CFC.sqrt (M.effect o) = M.effect o := by
      have h := (CFC.sqrt_nonneg (M.effect o)).posSemidef.1
      rw [h.eq, CFC.sqrt_mul_sqrt_self _ (M.positive o).nonneg]
    rw [← root, ← Matrix.trace_mul_cycle]
    exact (Complex.nonneg_iff.mp (pos.mul_mul_conjTranspose_same _).trace_nonneg).1
  · simp

open private OwfCommit.CHVOutputOracle.Report from OwfCommit.Extraction.CHV.OutputOracle

/-- Sum the conditional estimate over the actual states at a cut. The
history, context, recorded labels and tested event may all vary across
branches. The trace budget retains all scaling of these branches. -/
theorem recorded_pair_bound {Ω : Type} [Fintype Ω]
    (ctx : Ω → Fin contexts) (history : Ω → Transcript) (x y : Ω → Bits q₀)
    (ρ : Ω → Operator (registerSize (selectedState X c j cut)))
    (pos : ∀ w, (ρ w).PosSemidef) {M : ℝ} (mass : ∑ w, (ρ w).trace.re ≤ M)
    (accept : Ω → Option (OwfCommit.CHVOutputOracle.Report (contexts := contexts) X) → Bool)
    (hits : ∀ w r, accept w r = true →
      x w ≠ y w ∧ reports (P₀).index (x w) (y w) r = true) :
    (∑ w, ((terminalOutput X c j cut context (ctx w) (history w)).coarse (accept w) * ρ w).trace.re)
      ≤ M * (1 / (2 : ℝ)^β₀) := by
  rw [one_div, ← inv_pow, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left mass (by positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases diff : x w ≠ y w
  · refine le_trans ?_ (terminalOutput_bound X c j cut context (ctx w) (history w) diff (ρ w) (pos w))
    exact score_mono _ _ (pos w) (fun r ok => (hits w r ok).2)
  · have reject (r) : accept w r = false := Bool.eq_false_iff.mpr (fun ok => diff (hits w r ok).1)
    simp only [Measurement.coarse, reject, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
      Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
    exact mul_nonneg (by positivity) (Complex.nonneg_iff.mp (pos w).trace_nonneg).1

end Common

end
end OwfCommit.ExtractionBoundDescendants
