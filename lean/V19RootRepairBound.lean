import V19LocalRootLoss
import V19NativeGuessRepair

/-! Apply the grouped repair telescope to one actual native mask. The
bookkeeping uses one checkpoint and keeps the original root plan throughout. -/
namespace OwfCommit.V19RootRepairBound

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument
open RecorderMarginals RecorderFirstOccurrence SourceRootReadout RecordingCoverage
open CompilerTarget V19PublicKey V19RootCoverage Matrix
open scoped Classical ENNReal ComplexOrder Kronecker
noncomputable section

section Singleton

variable {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y] [DecidableEq Y] {d : ℕ}
  (P : Plan Ω E Y d) (ρ : State d)

/-- The native pre-root posterior is the sole checkpoint. -/
def checkpoint : Checkpoints Unit 1 d 1 where
  block _ _ := unitReference ρ.density
  block_pos _ _ := ρ.positive.submatrix _

private abbrev onePlan := fun _ : Unit => P
private abbrev oneSet (S : Finset Y) := fun (_ : Unit) (_ : Ω) => S

variable (W : ℕ) [NeZero W]

private abbrev decoration := fun (_ : Unit) (_ : Ω) =>
  InstrumentComposition.sample (PMF.pure (none : Option Empty)) d

private abbrev eraseDecoration := fun _ : Option Empty => (none : Option Y)

omit [DecidableEq Y] [NeZero W] in
private theorem decoration_outside (S : Finset Y) :
    uniformStopMass (decoratedWeight (W := W) (checkpoint ρ) (onePlan P) (decoration (Ω := Ω) (d := d))
      (eraseDecoration (Y := Y)))
      (fun z => Outside S (rootTrial z)) = V19NativeCoverage.outside P W ρ S := by
  unfold uniformStopMass V19NativeCoverage.outside
  apply congrArg (fun x : ℝ => x / (W : ℝ))
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  have coarse (z : RootPath Unit Ω E Y 1 W) :
      (∑ w : Fin W → Option Empty, if Outside S (historyTrial W z.2.2.2) j then
        decoratedWeight (checkpoint ρ) (onePlan P) decoration eraseDecoration (z,w) else 0) =
        if Outside S (historyTrial W z.2.2.2) j then liveWeight (checkpoint ρ) (fun _ : Unit => P.virtual W) z else 0 := by
    by_cases h : Outside S (historyTrial W z.2.2.2) j
    · simpa only [h,ite_true] using decorated_coarse (checkpoint ρ) (onePlan P) decoration eraseDecoration z
    · simp [h]
  simp_rw [show ∀ z : DecoratedRootPath Unit Ω E Y Empty 1 W, rootTrial z = historyTrial W z.1.2.2.2 from fun _ => rfl,
    coarse,Fintype.sum_prod_type,Fintype.sum_unique,liveWeight,checkpoint,Nat.cast_one,div_one]

variable (R : RecorderRepairCost.Program (onePlan P)) (S : Finset Y)
  (B : RecorderRepairCost.PrefixBounds (checkpoint ρ) R (oneSet (Ω := Ω) S) W)

/-- The weighted grouped-cycle and final-estimate rates on the original
positive root prefixes. -/
def rates : ℝ :=
  ((W-1 : ℕ) : ℝ) * RecorderRepairCost.weightedRate (checkpoint ρ) (onePlan P) B.cycleRate +
    RecorderRepairCost.weightedRate (checkpoint ρ) (onePlan P) B.finalRate

/-- Any entrance charge is paid only at the physical root instrument. The
decoration has one possible value and the outside term is the native one. -/
theorem singleton_bound (original : ℝ) :
    original - RecorderRepairCost.liveStoppedScore (checkpoint ρ) R W ≤
      (original - RecorderRepairCost.prefixScore (checkpoint ρ) R 0) +
        rates P ρ W R S B + (W : ℝ) * V19NativeCoverage.outside P W ρ S := by
  let entrance := original - RecorderRepairCost.prefixScore (checkpoint ρ) R 0
  let loss := original - RecorderRepairCost.liveStoppedScore (checkpoint ρ) R W
  let budget := entrance + rates P ρ W R S B
  have schedule : entrance + ((W-1 : ℕ) : ℝ) * RecorderRepairCost.weightedRate (checkpoint ρ) (onePlan P) B.cycleRate +
      RecorderRepairCost.weightedRate (checkpoint ρ) (onePlan P) B.finalRate ≤ budget := by
    dsimp only [budget,rates]
    rw [add_assoc]
  let steps := RecorderRepairCost.toStepsOnPrefixes B (decoration (Ω := Ω) (d := d)) (eraseDecoration (Y := Y))
    (s := 1) (loss := loss) (repairCost := budget) (by norm_num) original entrance le_rfl schedule
    (by simp [loss])
  have nonneg (z : DecoratedRootPath Unit Ω E Y Empty 1 W) :
      0 ≤ decoratedWeight (checkpoint ρ) (onePlan P) decoration eraseDecoration z := by
    unfold decoratedWeight WitnessDecoration.weight
    exact mul_nonneg (liveWeight_nonneg _ _ _) (Finset.prod_nonneg fun j _ => fineConditional_nonneg _ _ _ _ _ _ _)
  have bound := steps.bound nonneg (by norm_num)
  simpa only [loss,budget,one_mul,decoration_outside P ρ W S] using bound

end Singleton

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)

private abbrev A := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev J := (A I f).componentsPred n + 1
private abbrev s := (A I f).repetitionsPred n + 1
private abbrev Copy := Fin ((A I f).copies.count n)

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Source := V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites
private abbrev Word := Bits (F.width n)
private abbrev Mask := V19PostMaskCut.Masked C (V19OrderedRecorder.Memory F (A I f) n W
  (Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints)))

local notation "M₀" => (Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))

variable (ops : Fin ((A I f).copies.count n) → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
  (initial : Fin ((A I f).copies.count n) → Source (T := T) (sites := sites) (padded := padded)
    (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
  (root : Copy I f n → Transcript → Message → C.Control →
    Source (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) → Plan Ω E (Word (F := F) n) C.memory)
  (c : Fin (J I f n)) (i : Copy I f n) (negate : Bool)

variable (z : Mask I f C n (W := W) (T := T) (sites := sites) (padded := padded)
  (estimates := estimates) (seeds := seeds) (indices := indices) (fingerprints := fingerprints))

private abbrev atMask := root i z.transcript z.packet z.control (z.memory.sources i)
private abbrev effect := V19GuessEffect.binaryEffect I f n (rule I f) negate normal c i z.transcript z.packet z.control
private abbrev guess := V19GuessEffect.guessingInstrument I f n (rule I f) negate normal c i z.transcript z.packet z.control

/-- Use the given physical cycle and trial realization with the actual
native guessing instrument at this mask. -/
def nativeProgram
    (raw : RecorderRepairCost.Program (fun _ : Unit => atMask I f C n root i z)) :
    RecorderRepairCost.Program (fun _ : Unit => atMask I f C n root i z) :=
  {raw with guess := fun _ _ => guess I f C n normal c i negate z}

private theorem trace_unitReference_mul {d : ℕ} (K ρ : Operator d) :
    ((extendReference d 1 K) * unitReference ρ).trace = (K * ρ).trace := by
  have entry (i j : Fin d) (u v : Fin 1) : extendReference d 1 K (i,u) (j,v) = K i j := by
    change (K ⊗ₖ (1 : Operator 1)) (i,u) (j,v) = _
    rw [Matrix.kronecker_apply,Subsingleton.elim v u,Matrix.one_apply_eq,mul_one]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,unitReference,
    Matrix.submatrix_apply,Fintype.sum_prod_type,Fintype.sum_unique,entry]

omit [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W] in
private theorem guess_unit (ρ : Operator C.memory) :
    RecorderRepairCost.success (guess I f C n normal c i negate z) (unitReference ρ) =
      OpeningHybrid.born (effect I f C n normal c i negate z) ρ := by
  rw [V19NativeGuessRepair.native_score,trace_unitReference_mul]
  rfl

/-- The score difference agrees with the actual native local loss before
and after root capture, including the final stopped estimate. -/
theorem localLoss_eq (raw : RecorderRepairCost.Program (fun _ : Unit => atMask I f C n root i z)) :
    V19LocalRootLoss.localLoss I f C n normal ops initial root c i negate (some z) =
      OpeningHybrid.born (effect I f C n normal c i negate z) z.state.density -
        RecorderRepairCost.liveStoppedScore (checkpoint z.state)
          (nativeProgram I f C n normal root c i negate z raw) W := by
  rw [V19LocalRootLoss.stopped_score]
  simp only [RecorderRepairCost.liveStoppedScore,Fintype.sum_unique,Nat.cast_one,div_one,
    checkpoint,nativeProgram]
  simp_rw [unitReference_branch,guess_unit]

variable (raw : RecorderRepairCost.Program (fun _ : Unit => atMask I f C n root i z))
  (S : Finset (Word (F := F) n))
  (B : RecorderRepairCost.PrefixBounds (checkpoint z.state)
    (nativeProgram I f C n normal root c i negate z raw) (oneSet (Ω := Ω) S) W)

/-- The physical root's entrance loss, before the first estimate or cycle. -/
def entrance : ℝ :=
  OpeningHybrid.born (effect I f C n normal c i negate z) z.state.density -
    RecorderRepairCost.prefixScore (checkpoint z.state) (nativeProgram I f C n normal root c i negate z raw) 0

omit [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W] in
/-- Only the native guessing score enters the entrance charge. A private
workspace may change when the root result is erased. -/
theorem entrance_zero_of_score
    (scorePreserved : OpeningHybrid.born (effect I f C n normal c i negate z)
      (∑ ω, branchOperator (atMask I f C n root i z).root ω z.state.density) =
        OpeningHybrid.born (effect I f C n normal c i negate z) z.state.density) :
    entrance I f C n normal root c i negate z raw = 0 := by
  unfold entrance RecorderRepairCost.prefixScore RecorderRepairCost.atRoot
  simp only [Fintype.sum_unique,Nat.cast_one,div_one,nativeProgram,checkpoint]
  change _ - ∑ ω : Ω, ∑ h : Unit, RecorderRepairCost.success (guess I f C n normal c i negate z)
    (((atMask I f C n root i z).runCycles ω 0).branch h
      ((atMask I f C n root i z).root.branch ω (unitReference z.state.density))) = 0
  have still (ω : Ω) (h : Unit) : ((atMask I f C n root i z).runCycles ω 0).branch h
      ((atMask I f C n root i z).root.branch ω (unitReference z.state.density)) =
        (atMask I f C n root i z).root.branch ω (unitReference z.state.density) := by
    cases h
    exact Plan.prefix_zero_branch _ _ _
  simp only [still,Fintype.sum_unique]
  simp_rw [unitReference_branch,guess_unit]
  simp only [OpeningHybrid.born,← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum] at scorePreserved ⊢
  rw [scorePreserved,sub_self]

omit [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W] in
/-- Full-state preservation suffices for the earlier entrance interface. -/
theorem entrance_zero
    (undisturbed : (∑ ω, branchOperator (atMask I f C n root i z).root ω z.state.density) = z.state.density) :
    entrance I f C n normal root c i negate z raw = 0 :=
  entrance_zero_of_score I f C n normal root c i negate z raw
    (congrArg (OpeningHybrid.born (effect I f C n normal c i negate z)) undisturbed)

/-- A local native root loss is bounded by grouped repair on its actual
positive prefixes and the same outside mass used for root coverage. -/
theorem local_bound :
    V19LocalRootLoss.localLoss I f C n normal ops initial root c i negate (some z) ≤
      (entrance I f C n normal root c i negate z raw + rates (atMask I f C n root i z) z.state W
        (nativeProgram I f C n normal root c i negate z raw) S B) +
        (W : ℝ) * V19NativeCoverage.outside (atMask I f C n root i z) W z.state S := by
  rw [localLoss_eq I f C n normal ops initial root c i negate z raw]
  exact singleton_bound (atMask I f C n root i z) z.state W
    (nativeProgram I f C n normal root c i negate z raw) S B _

omit raw S B in
/-- Local quantitative hypotheses for the physical root plan at one mask. -/
structure LocalBounds (S : Finset (Word (F := F) n)) where
  wiring : RecorderRepairCost.Program (fun _ : Unit => atMask I f C n root i z)
  prefixes : RecorderRepairCost.PrefixBounds (checkpoint z.state)
    (nativeProgram I f C n normal root c i negate z wiring) (oneSet (Ω := Ω) S) W

omit raw S B in
private def repairAt (listed : Finset (Word (F := F) n))
    (bounds : LocalBounds I f C n normal root c i negate z listed) : ℝ :=
  entrance I f C n normal root c i negate z bounds.wiring +
    rates (atMask I f C n root i z) z.state W
      (nativeProgram I f C n normal root c i negate z bounds.wiring) listed bounds.prefixes

omit z raw S B in
/-- Average the local entrance, cycle and final-estimate charges with the
actual physical pre-root weights. A prior abort has no charge. -/
def repairMean (candidate : M₀ → Finset (Word (F := F) n))
    (bounds : ∀ m : M₀, LocalBounds I f C n normal root c i negate m (candidate m)) : ℝ :=
  V19MarkedMass.mean (preRootLaw I f C n normal ops initial root c i (W := W))
    (preRootIndex I f C n normal ops initial root c i) fun
      | none => 0
      | some m => repairAt I f C n normal root c i negate m (candidate m) (bounds m)

omit z raw S B in
/-- The original-weight repair charge requires a realization only for
reachable masks. Abort and unsupported masks have charge zero. -/
def repairMeanOnSupport (candidate : M₀ → Finset (Word (F := F) n))
    (bounds : ∀ m : M₀, some m ∈ (preRootLaw I f C n normal ops initial root c i (W := W)).support →
      LocalBounds I f C n normal root c i negate m (candidate m)) : ℝ :=
  V19MarkedMass.mean (preRootLaw I f C n normal ops initial root c i (W := W))
    (preRootIndex I f C n normal ops initial root c i) fun
      | none => 0
      | some m =>
        if live : some m ∈ (preRootLaw I f C n normal ops initial root c i (W := W)).support then
          repairAt I f C n normal root c i negate m (candidate m) (bounds m live)
        else 0

omit z raw S B in
private theorem repairMeanOnSupport_eq (candidate : M₀ → Finset (Word (F := F) n))
    (bounds : ∀ m : M₀, LocalBounds I f C n normal root c i negate m (candidate m)) :
    repairMeanOnSupport I f C n normal ops initial root c i negate candidate (fun m _ => bounds m) =
      repairMean I f C n normal ops initial root c i negate candidate bounds := by
  unfold repairMeanOnSupport repairMean V19MarkedMass.mean
  apply Finset.sum_congr rfl
  intro a _
  have live := ((preRootIndex I f C n normal ops initial root c i (W := W)) a).property
  generalize ((preRootIndex I f C n normal ops initial root c i (W := W)) a).val = m at live ⊢
  cases m with
  | none => rfl
  | some m => simp only [dite_eq_left live]

omit i z raw S B in
/-- Sum the repair bound over the physical pre-root support, using its
original weights and the same outside event. -/
theorem component_bound_onSupport (j : Fin (s I f n)) (candidate : M₀ → Finset (Word (F := F) n))
    (bounds : let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
      ∀ m : M₀, some m ∈ (preRootLaw I f C n normal ops initial root c copy (W := W)).support →
        LocalBounds I f C n normal root c copy negate m (candidate m)) :
    let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.rootGuessingLoss I f C n normal ops initial root some negate (W := W) c j ≤
      repairMeanOnSupport I f C n normal ops initial root c copy negate candidate bounds +
        (W : ℝ) * V19NativeCoverage.outsideMean I f C n normal ops initial root c copy candidate := by
  rw [V19LocalRootLoss.component_eq I f C n normal ops initial root c negate j]
  dsimp only
  let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
  unfold repairMeanOnSupport V19NativeCoverage.outsideMean V19MarkedMass.mean
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [mul_left_comm (W : ℝ),← mul_add]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have live := ((preRootIndex I f C n normal ops initial root c copy (W := W)) a).property
  generalize ((preRootIndex I f C n normal ops initial root c copy (W := W)) a).val = m at live ⊢
  cases m with
  | none => simp [V19LocalRootLoss.localLoss]
  | some m =>
    dsimp only
    rw [dite_eq_left live]
    exact local_bound I f C n normal ops initial root c copy negate m (bounds m live).wiring
      (candidate m) (bounds m live).prefixes

omit i z raw S B in
/-- The signed root loss is bounded by the mean repair and outside charges
when a realization is specified on all classical masks. -/
theorem component_bound (j : Fin (s I f n)) (candidate : M₀ → Finset (Word (F := F) n))
    (bounds : ∀ m : M₀, LocalBounds I f C n normal root c
      (V19MarkedDecomposition.componentCopies (A I f) n c j) negate m (candidate m)) :
    let copy := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.rootGuessingLoss I f C n normal ops initial root some negate (W := W) c j ≤
      repairMean I f C n normal ops initial root c copy negate candidate bounds +
        (W : ℝ) * V19NativeCoverage.outsideMean I f C n normal ops initial root c copy candidate := by
  have h := component_bound_onSupport I f C n normal ops initial root c negate j candidate (fun m _ => bounds m)
  simpa only [repairMeanOnSupport_eq] using h

end Native

end
end OwfCommit.V19RootRepairBound
