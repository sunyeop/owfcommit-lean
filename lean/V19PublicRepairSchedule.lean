import V19HeavySourceRepairLaw
import V19PublicModelSchedule

/-! Instantiate the source and root repair allowances with the CMSZ
estimation parameters. Only local estimator and grouped-repair laws enter
the scheduled binding theorem. -/
namespace OwfCommit.V19PublicRepairSchedule

open Filter Matrix ClassicalInteraction ProverInstruments RecorderInstrument SourceRootReadout
open NativeSenderOpening V19PublicKey V19NativeCoverage V19PrivateStopping CompilerTarget
open scoped Classical ENNReal ComplexOrder
noncomputable section

open private OwfCommit.SourceRootReadout.trace_unitReference from SourceRootReadout
open private OwfCommit.V19RootRepairBound.repairAt from V19RootRepairBound

/-- Use the same inverse cutoff for the tolerance and the repair tail. -/
def η (N : ℕ) : ℝ := (N : ℝ)⁻¹

def δ (N : ℕ) : ℝ := (η N)^2

/-- CMSZ's local discrepancy probability for a measurement with `K` bins. -/
def failure (K : ℝ) (N : ℕ) : ℝ := K*(δ N + η N)+4*Real.sqrt (δ N)

def cycle (K : ℝ) (N : ℕ) : ℝ := 2*η N+2*failure K N
def terminal (N : ℕ) : ℝ := η N+2*δ N
def stopCharge (T : ℕ) (K : ℝ) (N : ℕ) : ℝ := ((T-1 : ℕ) : ℝ)*cycle K N+terminal N

private theorem η_nonneg (N : ℕ) : 0 ≤ η N := inv_nonneg.mpr (Nat.cast_nonneg N)
private theorem δ_nonneg (N : ℕ) : 0 ≤ δ N := sq_nonneg _

private theorem stop_nonneg (T N : ℕ) {K : ℝ} (hK : 0 ≤ K) : 0 ≤ stopCharge T K N := by
  unfold stopCharge cycle terminal failure δ η
  positivity

private theorem cycle_affine (K : ℝ) (N : ℕ) : cycle (K+2) N = cycle 2 N + (2*(δ N+η N))*K := by
  unfold cycle failure
  ring

private theorem stop_le (T N : ℕ) (nonzero : 0 < N) (live : 0 < T) {K : ℝ} (hK : 0 ≤ K) :
    stopCharge T K N ≤ (T : ℝ)*(4*K+13)*η N := by
  have small : η N ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast nonzero)
  have square : δ N ≤ η N := by
    unfold δ
    nlinarith only [mul_nonneg (η_nonneg N) (sub_nonneg.mpr small)]
  have root : Real.sqrt (δ N) = η N := Real.sqrt_sq (η_nonneg N)
  have cycleBound : cycle K N ≤ (4*K+10)*η N := by
    rw [cycle,failure,root]
    nlinarith only [mul_le_mul_of_nonneg_left square hK]
  have finite : terminal N ≤ 3*η N := by unfold terminal; linarith only [square]
  have count : ((T-1 : ℕ) : ℝ) ≤ T := by exact_mod_cast Nat.sub_le T 1
  have one : (1 : ℝ) ≤ T := by exact_mod_cast live
  calc
    _ ≤ ((T-1 : ℕ) : ℝ)*((4*K+10)*η N)+3*η N :=
      add_le_add (mul_le_mul_of_nonneg_left cycleBound (Nat.cast_nonneg _)) finite
    _ ≤ (T : ℝ)*((4*K+10)*η N) + (T : ℝ)*(3*η N) :=
      add_le_add (mul_le_mul_of_nonneg_right count (mul_nonneg (by positivity) (η_nonneg N)))
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (η_nonneg N)))
    _ = _ := by ring

/-- Precision and cutoff chosen before running any source or root cycle. -/
def cutoff (n k G s T W K : ℕ) : ℕ := 128*G*s*(T+W+1)*(K+32)*(n+1)^k

private theorem cutoff_pos (n k T W K : ℕ) {G s : ℕ} (g : 0 < G) (h : 0 < s) :
    0 < cutoff n k G s T W K := by unfold cutoff; positivity

/-- The two calibrated per-copy charges, summed over a padded component,
fit the selected inverse-power allowance. -/
theorem calibrated (n k G s T W K : ℕ) (g : 0 < G) (h : 0 < s) (t : 0 < T) (w : 0 < W) :
    let N := cutoff n k G s T W K
    (s : ℝ)*(stopCharge T K N+stopCharge W 27 N) ≤ inversePower n k / G / 16 := by
  let N := cutoff n k G s T W K
  have npos := cutoff_pos n k T W K g h
  have coeffS : 4*(K : ℝ)+13 ≤ 8*((K : ℝ)+32) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have coeffR : (4*27+13 : ℝ) ≤ 8*((K : ℝ)+32) := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have ks := (stop_le T N npos t (Nat.cast_nonneg K)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeffS (Nat.cast_nonneg T)) (η_nonneg N))
  have kr := (stop_le W N npos w (by norm_num : (0 : ℝ) ≤ 27)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeffR (Nat.cast_nonneg W)) (η_nonneg N))
  have less : (s : ℝ)*(stopCharge T K N+stopCharge W 27 N) ≤
      (s : ℝ)*((T : ℝ)* (8*((K : ℝ)+32))*η N + (W : ℝ)*(8*((K : ℝ)+32))*η N) :=
    mul_le_mul_of_nonneg_left (add_le_add ks kr) (Nat.cast_nonneg s)
  have enlarged : (s : ℝ)*((T : ℝ)* (8*((K : ℝ)+32))*η N + (W : ℝ)*(8*((K : ℝ)+32))*η N) ≤
      8*(s : ℝ)*((T : ℝ)+W+1)*((K : ℝ)+32)*η N := by
    have nn : (0 : ℝ) ≤ 8*(s : ℝ)*((K : ℝ)+32)*η N := mul_nonneg (by positivity) (η_nonneg N)
    nlinarith only [nn]
  refine (less.trans enlarged).trans_eq ?_
  dsimp only [N,cutoff,η,inversePower]
  push_cast
  have gR : (G : ℝ) ≠ 0 := by exact_mod_cast g.ne'
  have sR : (s : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have space : (T : ℝ)+W+1 ≠ 0 := by positivity
  have labels : (K : ℝ)+32 ≠ 0 := by positivity
  have parameter : (n : ℝ)+1 ≠ 0 := by positivity
  rw [inv_pow]
  field_simp
  ring

private theorem weighted_singleton {Ω E X : Type} [Fintype Ω] [Fintype E] [Fintype X] {d : ℕ}
    (P : Plan Ω E X d) (s : State d) (f : Unit → Ω → ℝ) (b : ℝ) (cap : ∀ ω, f () ω ≤ b) :
    RecorderRepairCost.weightedRate (V19RootRepairBound.checkpoint s) (fun _ : Unit => P) f ≤ b := by
  unfold RecorderRepairCost.weightedRate RecorderRepairCost.atRoot
  simp only [Fintype.sum_unique,Nat.cast_one,div_one,V19RootRepairBound.checkpoint]
  calc
    _ ≤ ∑ ω, b*((P.root.branch ω (unitReference s.density)).trace.re) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (cap ω) ?_
      exact (Complex.nonneg_iff.mp ((P.root.branch_pos ω (s.positive.submatrix _)).trace_nonneg)).1
    _ = _ := by
      rw [← Finset.mul_sum,← Complex.re_sum,Instrument.sum_branch_trace,
        OwfCommit.SourceRootReadout.trace_unitReference,s.normalized,Complex.one_re,mul_one]

private theorem mean_affine {X : Type} {k : ℕ} (μ : PMF X) (e : Fin k ≃ μ.support)
    (f g : X → ℝ) {a b : ℝ} (bound : ∀ x ∈ μ.support, f x ≤ a*g x+b) :
    V19MarkedMass.mean μ e f ≤ a*V19MarkedMass.mean μ e g+b := by
  unfold V19MarkedMass.mean
  calc
    _ ≤ ∑ j, ProverResponseLaw.prefixWeight μ e j*(a*g (e j).val+b) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound _ (e j).property) ENNReal.toReal_nonneg
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,Finset.mul_sum,
        ProverResponseLaw.prefixWeight_sum,one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring

section Native

set_option maxHeartbeats 1200000
set_option maxRecDepth 1500

open V19PublicModel V19PublicModel.Recorder
open SourceStopExecution.Recorder
open private OwfCommit.V19PublicModel.A OwfCommit.V19PublicModel.copy OwfCommit.V19PublicModel.J
  OwfCommit.V19PublicModel.s OwfCommit.V19PublicModel.slots OwfCommit.V19PublicModel.fp OwfCommit.V19PublicModel.Protocol
  OwfCommit.V19PublicModel.positive OwfCommit.V19PublicModel.G OwfCommit.V19PublicModel.delta
  OwfCommit.V19PublicModel.mean OwfCommit.V19PublicModel.mean_le OwfCommit.V19PublicModel.allocation from V19PublicModel
open private OwfCommit.V19PublicModel.Recorder.D OwfCommit.V19PublicModel.Recorder.fullRepair
  OwfCommit.V19PublicModel.Recorder.outside from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private abbrev components (n : ℕ) := Fin (OwfCommit.V19PublicModel.J I f n)
private abbrev repetitions (n : ℕ) := Fin (OwfCommit.V19PublicModel.s I f n)
private abbrev mean (n : ℕ) := OwfCommit.V19PublicModel.mean I f n
private abbrev iAt {n : ℕ} := OwfCommit.V19PublicModel.copy (n := n) I f

variable {I f} {n : ℕ} {normal : (OwfCommit.V19PublicModel.A I f).normal n = true} {sign : Bool}
  (Q : V19PublicModel.Recorder I f n normal sign) (V : Q.Valid)

private abbrev physical := physicalOps I f Q.circuit n Q.ops
private abbrev savedInitial := rawInit I f n Q.initial (sites := OwfCommit.V19PublicModel.slots I f n)
private abbrev root := rawBase I f Q.circuit n Q.base (sites := OwfCommit.V19PublicModel.slots I f n)

private abbrev maskLaw (c : components I f n) (j : repetitions I f n) :=
  V19RootCoverage.preRootLaw I f Q.circuit n normal (physical Q) (savedInitial Q) (root Q) c (iAt I f c j) (W := Q.W)

-- The protected candidates used by the actual root repair certificate.
private abbrev candidates (c : components I f n) (j : repetitions I f n) :=
  V19CandidateCharge.candidates I f Q.circuit n normal (OwfCommit.V19PublicModel.positive I f normal) (V19SourceExtraction.heavySlack n)
    (OwfCommit.V19PublicModel.fp (d := d) n Q.b) (W := Q.W) (T := Q.T) (padded := Q.padded)
    (sites := OwfCommit.V19PublicModel.slots I f n) (estimates := Q.estimates) (indices := V19ProtectedMiss.indicesAt n) c j

private abbrev rootMean (c : components I f n) (j : repetitions I f n) :=
  V19RootRepairBound.repairMeanOnSupport I f Q.circuit n normal (physical Q) (savedInitial Q) (root Q)
    c (iAt I f c j) sign (candidates Q c j) (V.repair c j)

private abbrev sourceLoss (c : components I f n) (j : repetitions I f n) :=
  V19GuardedTransfer.sourceGuessingLoss I f Q.circuit n normal (physical Q) (savedInitial Q) (root Q) some sign (W := Q.W) c j

/-- The source repair measures one private index/fingerprint pair or the
failure bin. The already chosen slot, seed and estimate are held fixed. -/
def sourceBins : ℕ := V19ProtectedMiss.indicesAt n * 2^Q.b + 1

theorem sourceBins_eq : Fintype.card (Record (V19ProtectedMiss.indicesAt n) (2^Q.b)) = (sourceBins Q) := by
  simp [sourceBins,Nat.add_comm]

def nativeCutoff (k : ℕ) : ℕ := cutoff n k (OwfCommit.V19PublicModel.G I f n) (OwfCommit.V19PublicModel.s I f n) Q.T Q.W (sourceBins Q)

/-- The physical root entrance preserves the original native guessing
score on a reached mask, with its root outcome erased. -/
def RootEntrancePreserves : Prop :=
  ∀ c j m, some m ∈ (maskLaw Q c j).support →
    let i := iAt I f c j
    let effect := V19GuessEffect.binaryEffect I f n (V19Abort.rule I.wire f) sign normal c i
      m.transcript m.packet m.control
    OpeningHybrid.born effect
      (∑ ω, branchOperator ((root Q) i m.transcript m.packet m.control (m.memory.sources i)).root ω m.state.density) =
        OpeningHybrid.born effect m.state.density

theorem rootEntrance_of_full
    (preserves : ∀ c j m, some m ∈ (maskLaw Q c j).support →
      (∑ ω, branchOperator ((root Q) (iAt I f c j) m.transcript m.packet m.control
        (m.memory.sources (iAt I f c j))).root ω m.state.density) = m.state.density) :
    RootEntrancePreserves Q := by
  intro c j m reached
  dsimp only
  rw [preserves c j m reached]

/-- Local conditions on the already interpreted native repair instruments.
The root estimates use the actual grouped candidate measurement; its
number of bins can vary with the protected transcript. -/
structure Repair (N : ℕ) where
  source : ∀ c j (p : Row (Q.D c)), some p ∈
      (V19HeavyCapturedCut.before I f Q.circuit n normal Q.ops Q.initial Q.base c (iAt I f c j) (W := Q.W)).support →
    V19HeavySourceRepairLaw.EstimatorBounds (Q.ops (iAt I f c j) p.transcript p.control)
      (V19HeavySourceRepairLaw.nativeTest I f Q.circuit n normal c (iAt I f c j) sign p.transcript p.control)
      (η N) (δ N) (failure (sourceBins Q) N)
  rootPreserves : RootEntrancePreserves Q
  rootCycle : ∀ c j m (hm : some m ∈ (maskLaw Q c j).support) ω,
    (V.repair c j m hm).prefixes.cycleRate () ω ≤ cycle ((candidates Q c j m).card+2) N
  rootTerminal : ∀ c j m (hm : some m ∈ (maskLaw Q c j).support) ω,
    (V.repair c j m hm).prefixes.finalRate () ω ≤ terminal N

private theorem root_le {N : ℕ} (H : Repair Q V N) (c : components I f n) (j : repetitions I f n) :
    rootMean Q V c j ≤ stopCharge Q.W 27 N := by
  let i := iAt I f c j
  let μ := maskLaw Q c j
  let e := V19RootCoverage.preRootIndex I f Q.circuit n normal (physical Q) (savedInitial Q) (root Q) c i (W := Q.W)
  let card := fun m => Option.elim m 0 (fun z => ((candidates Q c j z).card : ℝ))
  let gain := ((Q.W-1 : ℕ) : ℝ) * (2*(δ N+η N))
  have hgain : 0 ≤ gain := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (δ_nonneg _) (η_nonneg _)))
  have base : 0 ≤ stopCharge Q.W 2 N := stop_nonneg _ _ (by norm_num)
  have count : V19MarkedMass.mean μ e card ≤ 25 := by
    exact V19RecordedRootMean.candidateMean_le I f Q.circuit n normal Q.ops Q.initial Q.base
      (OwfCommit.V19PublicModel.positive I f normal) (V19SourceExtraction.heavySlack n) (OwfCommit.V19PublicModel.fp (d := d) n Q.b) c i (W := Q.W)
  unfold rootMean V19RootRepairBound.repairMeanOnSupport
  apply (mean_affine μ e _ card (a := gain) (b := stopCharge Q.W 2 N) ?_).trans
  swap
  · intro m hm
    cases m with
    | none => simpa [card] using base
    | some m =>
      dsimp only [μ,maskLaw] at hm
      let P := (root Q) i m.transcript m.packet m.control (m.memory.sources i)
      let R := V.repair c j m hm
      have cycleCap := weighted_singleton P m.state R.prefixes.cycleRate _ (H.rootCycle c j m hm)
      have lastCap := weighted_singleton P m.state R.prefixes.finalRate _ (H.rootTerminal c j m hm)
      simp only [dite_eq_left hm,card,Option.elim_some]
      unfold OwfCommit.V19RootRepairBound.repairAt
      rw [V19RootRepairBound.entrance_zero_of_score I f Q.circuit n normal (root Q) c i sign m R.wiring
        (H.rootPreserves c j m hm),zero_add]
      apply (add_le_add (mul_le_mul_of_nonneg_left cycleCap (Nat.cast_nonneg _)) lastCap).trans_eq
      rw [cycle_affine]
      dsimp only [gain,stopCharge]
      ring
  calc
    _ ≤ gain*25+stopCharge Q.W 2 N := add_le_add (mul_le_mul_of_nonneg_left count hgain) le_rfl
    _ = _ := by
      rw [show (27 : ℝ) = 25+2 by norm_num]
      unfold stopCharge
      rw [cycle_affine]
      dsimp only [gain]
      ring

private theorem source_le {N : ℕ} (H : Repair Q V N) (c : components I f n) (j : repetitions I f n) :
    sourceLoss Q c j ≤ stopCharge Q.T (sourceBins Q) N :=
  V19HeavySourceRepairLaw.sourceGuessingLoss_le I f Q.circuit n normal Q.ops Q.initial Q.base c sign j
    (stop_nonneg _ _ (Nat.cast_nonneg (sourceBins Q))) (H.source c j) (W := Q.W)

/-- The original abstract averaged repair allowance follows from the
measured local source and root laws with the calibrated primitive cutoff. -/
theorem repair_budget (k : ℕ) (H : Repair Q V (nativeCutoff Q k)) :
    mean I f n (Q.baseRepair V) ≤ OwfCommit.V19PublicModel.delta I f n k/16 := by
  let N := nativeCutoff Q k
  have total : 0 ≤ stopCharge Q.T (sourceBins Q) N + stopCharge Q.W 27 N :=
    add_nonneg (stop_nonneg _ _ (Nat.cast_nonneg (sourceBins Q))) (stop_nonneg _ _ (by norm_num))
  apply (OwfCommit.V19PublicModel.mean_le I f n _ total _ ?_).trans
  swap
  · intro c j
    have eq : Q.baseRepair V c j = sourceLoss Q c j + rootMean Q V c j := by
      unfold V19PublicModel.Recorder.baseRepair OwfCommit.V19PublicModel.Recorder.fullRepair V19HeavyBindingBound.repairBudget
      change sourceLoss Q c j + (rootMean Q V c j + (Q.W : ℝ)*Q.outside c j) - (Q.W : ℝ)*Q.outside c j = _
      ring
    rw [eq]
    exact add_le_add (source_le Q V H c j) (root_le Q V H c j)
  exact calibrated n k (OwfCommit.V19PublicModel.G I f n) (OwfCommit.V19PublicModel.s I f n) Q.T Q.W (sourceBins Q)
    (by dsimp [OwfCommit.V19PublicModel.G,V19OrderedPublic.publicCount,V19PendingSelection.padded]; positivity)
    (Nat.succ_pos _) (Nat.succ_pos _) (Nat.succ_pos _)

end Native

section Public

set_option maxHeartbeats 1000000

open V19PublicModel V19PublicModel.Recorder
open V19PublicModelSchedule (trials stops paddedSlots)
open private OwfCommit.V19PublicModel.A OwfCommit.V19PublicModel.Protocol OwfCommit.V19PublicModel.allocation
  from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {M : ComputationModel d} {B : SenderSemantics}

/-- The finite run specifies the primitive local CMSZ guarantees. Both
the sampling and averaged repair allowances follow from the schedule. -/
structure Length (a : B.Attack) (sign : Bool) (k exponent n : ℕ)
    (attack : F.Attack) (inverter : M.UniformQPT) where
  normal : (OwfCommit.V19PublicModel.A I f).normal n = true
  recorder : Recorder I f n normal sign
  valid : recorder.Valid
  scheduled : recorder.W = trials I f n k ∧ recorder.T = stops I f n k ∧ recorder.padded = paddedSlots I f n
  openingMap : OpeningRepresentation.Map recorder.opening (B.openingTest (OwfCommit.V19PublicModel.Protocol I f) a n)
  implementsCollision : recorder.collision = F.targetHashGame.experiment attack n
  pairExtraction : V19PublicModel.Extraction f (M.run inverter) n (mean I f n recorder.pair)
    (OwfCommit.V19PublicModel.allocation I f n k recorder.W / (recorder.T : ℝ)) (inversePower n exponent)
  localRepair : Repair recorder valid (nativeCutoff recorder k)

def Length.toScheduled {a : B.Attack} {sign : Bool} {k exponent n : ℕ} {attack : F.Attack}
    {inverter : M.UniformQPT} (Q : Length I f a sign k exponent n attack inverter) :
    V19PublicModelSchedule.Length I f a sign k exponent n attack inverter where
  normal := Q.normal
  recorder := Q.recorder
  valid := Q.valid
  scheduled := Q.scheduled
  openingMap := Q.openingMap
  implementsCollision := Q.implementsCollision
  pairExtraction := Q.pairExtraction
  repairBudget := repair_budget Q.recorder Q.valid k Q.localRepair

structure Uniform (a : B.Attack) (sign : Bool) (k : ℕ) where
  collisionProgram : F.Attack
  inverter : M.UniformQPT
  inversionExponent : ℕ
  runs : ∀ᶠ n in atTop, Nonempty (Length I f a sign k inversionExponent n collisionProgram inverter)

structure Implementation (M : ComputationModel d) (B : SenderSemantics) where
  efficient : B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f)
  target : NativeTargetHash.ClassicalTargetReduction F M f
  hashInput : ∃ c k : ℕ, ∀ n, F.input n ≤ c*(n+1)^k
  compile : ∀ (a : B.Attack) (sign : Bool) (k : ℕ), Nonempty (Uniform I f (M := M) a sign k)

def Implementation.toScheduled (S : Implementation I f M B) : V19PublicModelSchedule.Implementation I f M B where
  efficient := S.efficient
  target := S.target
  hashInput := S.hashInput
  compile a sign k := by
    obtain ⟨P⟩ := S.compile a sign k
    exact ⟨⟨P.collisionProgram,P.inverter,P.inversionExponent,P.runs.mono fun _ ⟨Q⟩ => ⟨Q.toScheduled I f⟩⟩⟩

theorem commitment (hf : IsPostQuantumOWF M f) (S : Implementation I f M B) :
    B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.V19PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.V19PublicModel.Protocol I f) ∧ CollapseBinding B.execution (OwfCommit.V19PublicModel.Protocol I f) :=
  V19PublicModelSchedule.commitment I f hf (S.toScheduled I f)

omit I f in
theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Implementation I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨S⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.V19PublicModel.Protocol I f,commitment I f hf S⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R)
    (hf : IsPostQuantumOWF M f) (S : Implementation I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.V19PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.V19PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.V19PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.V19PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  V19PublicModelSchedule.argument I f D hf (S.toScheduled I f) U C N backend honest

end Public

section Cost

open V19PublicModelSchedule (trials stops)
open private OwfCommit.V19PublicModel.G OwfCommit.V19PublicModel.s from V19PublicModel
open private OwfCommit.V19Grid.depth_power_le from V19Grid

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)

private theorem index_bound (n : ℕ) : V19ProtectedMiss.indicesAt n ≤ 2^(1680+38 : ℕ)*(n+1)^38 := by
  have exp : V19Parameters.output n 0 ≤ 1680+38*V19Parameters.depth n := by
    unfold V19Parameters.output V19Parameters.k
    omega
  calc
    _ ≤ 2^(1680+38*V19Parameters.depth n) := Nat.pow_le_pow_right (by decide) exp
    _ = 2^1680*(2^V19Parameters.depth n)^38 := by rw [pow_add,Nat.mul_comm 38,pow_mul]
    _ ≤ 2^1680*(2*(n+1))^38 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (OwfCommit.V19Grid.depth_power_le n) _)
    _ = _ := by rw [mul_pow,← mul_assoc,← pow_add]

set_option maxHeartbeats 500000 in
/-- With polynomial fingerprint range, the inverse tolerance and the repair
cutoff are polynomial at the actual public root/source schedules. The
inverse repeat-estimate error is the square of this cutoff. -/
theorem cutoff_polynomial (k : ℕ) (range : ℕ → ℕ)
    (hash : ∃ c a : ℕ, ∀ n, F.input n ≤ c*(n+1)^a)
    (rangePoly : ∃ c a : ℕ, ∀ n, range n ≤ c*(n+1)^a) :
    ∃ degree : ℕ, ∀ᶠ n in atTop,
      cutoff n k (OwfCommit.V19PublicModel.G I f n) (OwfCommit.V19PublicModel.s I f n)
        (stops I f n k) (trials I f n k) (V19ProtectedMiss.indicesAt n*range n+1) ≤ (n+1)^degree := by
  obtain ⟨l,clocks⟩ := V19PublicModelSchedule.polynomial I f hash k
  obtain ⟨c,a,hr⟩ := rangePoly
  let C := 2^(1680+38 : ℕ)*c+33
  let e := l+(l+(l+((38+a)+k)))
  refine ⟨e+1,?_⟩
  filter_upwards [clocks,eventually_ge_atTop (384*C)] with n sizes large
  let x := n+1
  let G := OwfCommit.V19PublicModel.G I f n
  let s := OwfCommit.V19PublicModel.s I f n
  let W := trials I f n k
  let T := stops I f n k
  let r := V19OrderedPublic.repetitionCount I f n
  have gPos : 0 < G := by dsimp [G,OwfCommit.V19PublicModel.G,V19OrderedPublic.publicCount,V19PendingSelection.padded]; positivity
  have rPos : 0 < r := by dsimp [r,V19OrderedPublic.repetitionCount,V19PendingSelection.padded]; positivity
  have wPos : 0 < W := by dsimp [W,trials,V19PendingSelection.padded]; positivity
  have product : G^2*r*W ≤ x^l := sizes.1
  have gLe : G ≤ x^l := by
    have sq : G ≤ G^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ gPos
    exact ((sq.trans (Nat.le_mul_of_pos_right _ rPos)).trans (Nat.le_mul_of_pos_right _ wPos)).trans product
  have sLe : s ≤ x^l := by
    have le : s ≤ r := V19PendingSelection.le_padded _
    exact (le.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < G^2)).trans
      (Nat.le_mul_of_pos_right _ wPos))).trans product
  have wLe : W ≤ x^l := (Nat.le_mul_of_pos_left _ (by positivity : 0 < G^2*r)).trans product
  have tLe : T ≤ x^l := sizes.2.1
  have loop : T+W+1 ≤ 3*x^l := by
    have one : 1 ≤ x^l := Nat.succ_le_of_lt (by dsimp [x]; positivity)
    calc
      _ ≤ x^l+x^l+x^l := Nat.add_le_add (Nat.add_le_add tLe wLe) one
      _ = _ := by ring
  have bins : V19ProtectedMiss.indicesAt n*range n+1+32 ≤ C*x^(38+a) := by
    have one : 1 ≤ x^(38+a) := Nat.succ_le_of_lt (by dsimp [x]; positivity)
    calc
      _ ≤ (2^(1680+38 : ℕ)*x^38)*(c*x^a)+33 := Nat.add_le_add_right (Nat.mul_le_mul (index_bound n) (hr n)) 33
      _ = (2^(1680+38 : ℕ)*c)*x^(38+a)+33 := by rw [pow_add x 38 a, mul_mul_mul_comm]
      _ ≤ _ := by unfold C; rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ one) _
  have scale : cutoff n k G s T W (V19ProtectedMiss.indicesAt n*range n+1) ≤ 384*C*x^e := by
    unfold cutoff
    calc
      _ ≤ 128*x^l*x^l*(3*x^l)*(C*x^(38+a))*x^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ gLe) sLe) loop) bins)
      _ = _ := by
        have combine (C x l a k : ℕ) : 128*x^l*x^l*(3*x^l)*(C*x^(38+a))*x^k =
            384*C*x^(l+(l+(l+((38+a)+k)))) := by simp only [pow_add]; ring
        exact combine C x l a k
  exact scale.trans (by rw [pow_succ,mul_comm (384*C)]; exact Nat.mul_le_mul_left _ (large.trans (Nat.le_succ n)))

end Cost

end
end OwfCommit.V19PublicRepairSchedule
