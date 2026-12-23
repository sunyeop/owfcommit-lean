import V19CHVGateAssembly
import V19UniformEstimateActiveCMSZ
import V19UniformCollisionPublic

/-! The public protocol with the scheduled CMSZ estimator and repair, the
compiled two-stage collision program, and the approximate CHV gate reader.
Registration and synthesis of the physical programs depend on the
adversary language of the underlying model. -/
namespace OwfCommit.V19FiniteGateCompiler

open Filter V19PublicKey NativeSenderOpening RecorderInstrument ProverInstruments V19PublicRepairSchedule
open V19PublicModelSchedule (trials stops)
open V19ApproximateInverter (model owf_iff)
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19PublicModel.Protocol OwfCommit.V19PublicModel.allocation from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy (n : ℕ) := Fin ((A I f).copies.count n)
private abbrev Comp (n : ℕ) := Fin ((A I f).componentsPred n+1)
private abbrev Rep (n : ℕ) := Fin ((A I f).repetitionsPred n+1)

def precision (n k b : ℕ) := cutoff n k (V19OrderedPublic.publicCount I f n) ((A I f).repetitionsPred n+1)
  (stops I f n k) (trials I f n k) (V19ProtectedMiss.indicesAt n*2^b+1)

private abbrev pairs (n k b : ℕ) := V19UniformEstimateCutoff.pairs (precision I f n k b)

/-- The small reflected sender with the physical root plan. The source
estimator, its number of rounds, and the source repair are built below. -/
structure Sender (n : ℕ) where
  circuit : Circuit
  reflects : V19InstrumentReflection.Implementation circuit
  Outcome : Type
  Estimate : Type
  finiteOutcome : Fintype Outcome
  finiteEstimate : Fintype Estimate
  factory : Copy I f n → Transcript → Message → circuit.Control →
    @Plan Outcome Estimate (Bits (F.width n)) circuit.memory finiteOutcome finiteEstimate inferInstance
  blank : Fin circuit.memory
  ref : ℕ
  reference : Fin ref

def Sender.install {n : ℕ} (S : Sender I f n) (normal : (A I f).normal n = true) (sign : Bool) (k b : ℕ) :
    V19OperationalSourceEstimate.Input I f n normal sign k b (pairs I f n k b) where
  circuit := S.circuit
  reflects := S.reflects
  Outcome := S.Outcome
  Estimate := S.Estimate
  finiteOutcome := S.finiteOutcome
  finiteEstimate := S.finiteEstimate
  factory := S.factory
  blank := S.blank
  ref := S.ref
  reference := S.reference
  repair := by
    letI := S.finiteOutcome
    letI := S.finiteEstimate
    exact V19UniformEstimateRepair.nativeFamily I f S.circuit n normal S.reflects sign (pairs I f n k b) k b
      S.factory S.blank (precision I f n k b)

theorem Sender.precision_eq {n : ℕ} (S : Sender I f n) (normal : (A I f).normal n = true) (sign : Bool) (k b : ℕ) :
    nativeCutoff (S.install I f normal sign k b).native.recorder k = precision I f n k b := by
  let X := (S.install I f normal sign k b).native
  change nativeCutoff X.recorder k = _
  unfold nativeCutoff
  rw [X.scheduled.1,X.scheduled.2.1]
  rfl

theorem Sender.pairs_eq {n : ℕ} (S : Sender I f n) (normal : (A I f).normal n = true) (sign : Bool) (k b : ℕ) :
    pairs I f n k b = V19UniformEstimateCutoff.nativePairs (S.install I f normal sign k b).native.recorder k := by
  rw [V19UniformEstimateCutoff.nativePairs,S.precision_eq]
  
variable {I f} {sign : Bool} {k v : ℕ} {C : ℕ → ℕ+}
private abbrev width (n : ℕ) := V19HeavyPooledBudget.bits (d := d) n v (C n)

structure Description (I : Index F) (f : FunctionFamily d) (sign : Bool) (k v : ℕ) (C : ℕ → ℕ+) where
  sender : ∀ n, (A I f).normal n = true → Sender I f n
  endpoints : ∀ n normal (c : Comp I f n) (j : Rep I f n),
    V19OperationalPooledCHV.Endpoint ((sender n normal).install I f normal sign k (width (d := d) (v := v) (C := C) n)).native (C n) c j

variable (S : Description I f sign k v C)

abbrev Description.input (n : ℕ) (normal : (A I f).normal n = true) :=
  (S.sender n normal).install I f normal sign k (width (d := d) (v := v) (C := C) n)

def Description.family := V19OperationalSourceEstimate.pooledFamily S.input S.endpoints

/-- Analytic repeat bound on the specific finite two-projector estimator.
The public cutoff is applied to this bound for each finite instrument. -/
def RepeatBound := ∀ {m : ℕ} (G : V19PhysicalReadout.Dilation m) (N : ℕ) (_ : 0 < N) (ρ : State m),
  let t := V19UniformEstimateCutoff.pairs N
  SourceStopExecution.eventProb (V19HeavyInstalledEstimate.repeatLaw (V19HeavySourceEstimate.estimator G t) ρ)
    (fun a => η N / 2 < |V19HeavyInstalledEstimate.rawValue t a.1 - V19HeavyInstalledEstimate.rawValue t a.2|) ≤
      V19UniformEstimateSpectator.repeatEnvelope N

section Source
variable (n : ℕ) (h : (A I f).normal n = true)
local notation "E₀" => (S.input n h)
local notation "Q₀" => V19OperationalPooledCHV.Native.recorder (V19OperationalSourceEstimate.Input.native E₀)
local notation "prec" => nativeCutoff Q₀ k

/-- The analytic inputs are stated once on general finite measurements;
neither mentions a transcript, a copy, or this adversary. -/
structure Estimates : Prop where
  repeated : RepeatBound
  repair : ∀ N : ℕ, 0 < N → V19UniformEstimateActiveCMSZ.AnalyticRepair N

theorem installed_source (analysis : Estimates) : (E₀).SourceTails := by
  apply V19UniformEstimateActiveCMSZ.sourceTails E₀
  · unfold V19UniformEstimateActiveCMSZ.Installed
    rw [(S.sender n h).precision_eq]
    rfl
  · exact (S.sender n h).pairs_eq I f h sign k _
  · exact fun G ρ => analysis.repeated G prec (V19UniformEstimateCutoff.native_positive Q₀ k) ρ
  · exact analysis.repair prec (V19UniformEstimateCutoff.native_positive Q₀ k)

end Source

private def exponent (n k : ℕ) := Nat.clog 2 (200 * V19OrderedPublic.repetitionCount I f n *
  ((V19OrderedPublic.publicCount I f n)^2 * (n+1)^(k+k)) + 1)

private theorem slotWidth (n : ℕ) (normal : (A I f).normal n = true) :
    (S.input n normal).native.recorder.W = 2^exponent (I := I) (f := f) n k :=
  (S.input n normal).native.scheduled.1

private theorem regular : ∃ N, ∀ n ≥ N, (A I f).normal n = true :=
  eventually_atTop.mp (V19Parameters.eventual_normal.mono fun n h => (V19Grid.normal_iff I.wire f n).mpr h)

private abbrev N := (regular (I := I) (f := f)).choose
private abbrev normal := (regular (I := I) (f := f)).choose_spec

/-- One physical adversary across lengths, with inactive code below the
fixed normal-length cutoff and a saved quantum state across the key boundary. -/
def Description.collision : V19UniformCollisionBackend.Attack F :=
  V19UniformCollisionPublic.heavyFamily (normal (I := I) (f := f))
    (fun n h => (S.input n (normal (I := I) (f := f) n h)).native.recorder)
    (fun n => exponent (I := I) (f := f) n k) (fun n _ => slotWidth S n _)

variable {B : SenderSemantics} {M : ComputationModel d}

/-- Evidence on the actual root and source instruments, including the
original sender's opening test. The collision program is already fixed. -/
structure Local (a : B.Attack) (n : ℕ) (h : (A I f).normal n = true) where
  word : (S.input n h).native.ReachedRootLaw
  root : (S.input n h).native.RootRepair
  rates : (S.input n h).RootRates word root
  opening : (S.input n h).OpeningMap a

/-- Model-level circuits for the selected CHV prefix and its terminal isometry.
The approximation is bounded at the actual gate input for every target. -/
structure Inverter (M : ComputationModel d) where
  prepare : V19CHVInverter.Prefix S.family
  gates : V19CHVGateAssembly.Circuits S.family
  machine : M.UniformQPT
  executes : M.run machine = V19CHVGateAssembly.controller S.family (V19CHVGateAssembly.measured S.family gates)
  error : ℕ → ℝ≥0∞
  negligible : Negligible error
  accuracy : ∀ᶠ n in atTop, ∀ h c j v,
    let G := gates n h c j v
    let P := prepare n h c j v
    let D := ((S.family.endpoint n h c j).readout v).measured
    2*(‖P.state-G.state‖+‖V19CHVControlledRead.controlled D G.state-G.terminal G.state‖) ≤ (error n).toReal

def Inverter.implementation (U : Inverter S M) : V19ApproximateInverter.Implementation M S.family.pooled :=
  V19CHVGateAssembly.ofGateError S.family U.prepare U.gates U.machine U.executes U.error U.negligible U.accuracy

structure Compiled (a : B.Attack) where
  inverter : Inverter S M
  attack : F.Attack
  registration : V19UniformCollisionBackend.Registration F attack S.collision
  localRuns : ∀ᶠ n in atTop, ∀ h, Nonempty (Local S a n h)

theorem registered {a : B.Attack} (P : Compiled S (M := M) a) (n : ℕ) (h : N (I := I) (f := f) ≤ n) :
    (S.input n (normal (I := I) (f := f) n h)).native.recorder.collision = F.targetHashGame.experiment P.attack n :=
  V19UniformCollisionPublic.registered_heavy_game _ _ _ _ P.registration n h

set_option maxHeartbeats 1200000 in
def reductions (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) (B : SenderSemantics)
    (estimates : Estimates)
    (honest : B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f))
    (hash : NativeTargetHash.ClassicalTargetReduction F M f)
    (hashWidth : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (imageWidth : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l)
    (C : ℕ → ℕ+) (growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l)
    (compile : ∀ (a : B.Attack) (sign : Bool) (k v : ℕ),
      ∃ S : Description I f sign k v C, Nonempty (Compiled S (M := M) a)) :
    V19PublicRepairSchedule.Implementation I f (model M) B where
  efficient := honest
  target := V19ApproximateInverter.target hash
  hashInput := hashWidth
  compile a sign k := by
    obtain ⟨c,l,image⟩ := imageWidth
    obtain ⟨v,e,_,cal⟩ := V19HeavyPooledBudget.calibration I f k C hashWidth ⟨c,l,Eventually.of_forall image⟩ growth
    obtain ⟨S,⟨P⟩⟩ := compile a sign k v
    let machine : (model M).UniformQPT := ⟨S.family.pooled,P.inverter.implementation S⟩
    refine ⟨⟨P.attack,machine,e,?_⟩⟩
    filter_upwards [P.localRuns,cal,eventually_ge_atTop (N (I := I) (f := f))] with n localRun budget large
    have h := normal (I := I) (f := f) n large
    obtain ⟨r⟩ := localRun h
    let X := (S.input n h).native
    refine ⟨S.family.repairLength a P.attack machine rfl n e h (X.valid r.word r.root)
      (V19HeavyRootCompatibility.operationalToInterface I f X.circuit n h X.reflects sign X.factory X.blank k _
        X.estimates X.ref X.reference X.estimate X.repair r.opening) (registered S P n large)
      ((S.input n h).calibratedRepair r.word r.root (installed_source S n h estimates) r.rates) ?_⟩
    change inversePower n e ≤ ((OwfCommit.V19PublicModel.allocation I f n k X.recorder.W / (X.recorder.T : ℝ)) /
      (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / _ - _
    rw [X.scheduled.1,X.scheduled.2.1]
    change inversePower n e ≤ (V19HeavyPooledBudget.threshold I f n k /
      (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / _ - _
    simpa only [V19SourceBudget.cast_denominator,V19HeavyPooledCHV.denominator,V19HeavyPooledCHV.fingerprintLoss]
      using budget.2

private theorem extendBound {g : ℕ → ℕ} {l : ℕ} (eventual : ∀ᶠ n in atTop, g n ≤ (n+1)^l) :
    ∃ c a : ℕ, ∀ n, g n ≤ c*(n+1)^a := by
  obtain ⟨N,large⟩ := eventually_atTop.mp eventual
  let c := 1 + ∑ j : Fin N, g j
  refine ⟨c,l,fun n => ?_⟩
  by_cases h : N ≤ n
  · exact (large n h).trans (Nat.le_mul_of_pos_left _ (by dsimp [c]; omega))
  · let j : Fin N := ⟨n,by omega⟩
    have one : g n ≤ ∑ z : Fin N, g z := Finset.single_le_sum (f := fun z : Fin N => g z)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact (one.trans (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_right _ (by positivity))

/-- Both the physical repair cutoff and the actual number of estimator
pairs are polynomial at the fingerprint width used by the reductions. -/
theorem estimator_polynomial (I : Index F) (f : FunctionFamily d) (k v : ℕ) (C : ℕ → ℕ+)
    (hash : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l)
    (image : ∃ c l : ℕ, ∀ n, d n ≤ c*(n+1)^l)
    (growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (C n : ℕ) ≤ c*(n+1)^l) :
    ∃ e : ℕ, ∀ᶠ n in atTop,
      let b := V19HeavyPooledBudget.bits (d := d) n v (C n)
      precision I f n k b ≤ (n+1)^e ∧ pairs I f n k b + 1 ≤ (n+1)^e := by
  obtain ⟨c,l,image⟩ := image
  obtain ⟨g,ranges⟩ := V19SourceBudget.range_eventually_poly d C v ⟨c,l,Eventually.of_forall image⟩ growth
  let b := fun n => V19HeavyPooledBudget.bits (d := d) n v (C n)
  have range : ∀ᶠ n in atTop, 2^b n ≤ (n+1)^g := ranges
  obtain ⟨e,hs⟩ := V19PublicRepairSchedule.cutoff_polynomial I f k (fun n => 2^b n) hash (extendBound range)
  refine ⟨e*4+1,?_⟩
  filter_upwards [hs,eventually_ge_atTop 32] with n hi hn
  have base : precision I f n k (b n) ≤ (n+1)^e := hi
  have pos : 0 < precision I f n k (b n) := by
    unfold precision cutoff V19OrderedPublic.publicCount V19PendingSelection.padded
    positivity
  have clocks := V19UniformEstimateCutoff.pairs_add_one _ pos
  have bound := Nat.mul_le_mul (show 32 ≤ n+1 by omega) (Nat.pow_le_pow_left base 4)
  have result : pairs I f n k (b n) + 1 ≤ (n+1)^(e*4+1) := by
    rw [pairs,clocks,pow_succ (n+1) (e*4),pow_mul,Nat.mul_comm _ (n+1)]
    exact bound
  exact ⟨base.trans (Nat.pow_le_pow_right (by omega) (by omega)),result⟩

/-- The model provides the honest algorithms, the base hash reduction,
and a uniform physical implementation for each sender and requested accuracy. -/
structure Backend (I : Index F) (f : FunctionFamily d) (M : ComputationModel d) (B : SenderSemantics) where
  estimates : Estimates
  honest : B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f)
  hash : NativeTargetHash.ClassicalTargetReduction F M f
  width : ∃ c l : ℕ, ∀ n, F.input n ≤ c*(n+1)^l
  constant : ℕ → ℕ+
  growth : ∃ c l : ℕ, ∀ᶠ n in atTop, (constant n : ℕ) ≤ c*(n+1)^l
  compile : ∀ (a : B.Attack) (sign : Bool) (k v : ℕ),
    ∃ S : Description I f sign k v constant, Nonempty (Compiled S (M := M) a)

theorem commitment (hf : IsPostQuantumOWF M f) (K : Backend I f M B) :
    B.uniformClassicalP (OwfCommit.V19PublicModel.Protocol I f) ∧ PerfectlyCorrect (OwfCommit.V19PublicModel.Protocol I f) ∧
      StatisticallyHiding B.execution (OwfCommit.V19PublicModel.Protocol I f) ∧ CollapseBinding B.execution (OwfCommit.V19PublicModel.Protocol I f) :=
  V19PublicRepairSchedule.commitment I f ((owf_iff M f).mpr hf)
    (reductions I f M B K.estimates K.honest K.hash K.width hf.outputLength K.constant K.growth K.compile)

theorem mainClaim (M : ComputationModel d) (B : SenderSemantics)
    (build : ∀ f : FunctionFamily d, (∃ p : M.ClassicalP, M.eval p = f) →
      (∃ c k : ℕ, ∀ n, d n ≤ c*(n+1)^k) →
      ∃ (F : NativeTargetHash.Family) (I : Index F), Nonempty (Backend I f M B)) :
    MainClaim M B.execution := by
  intro f hf
  obtain ⟨_,I,⟨K⟩⟩ := build f hf.computable hf.outputLength
  exact ⟨OwfCommit.V19PublicModel.Protocol I f,commitment hf K⟩

open ArgumentReduction ArgumentTheorem VerifiedSimulation in
theorem argument {K R} (D : WitnessPreservingReduction K R) (hf : IsPostQuantumOWF M f) (S : Backend I f M B)
    (U : ProverInstruments.Family R) (C : CircuitSoundness.Compilation D U B.execution (OwfCommit.V19PublicModel.Protocol I f))
    (N : NativePrograms) {G : SimulatorCost.GateSet} (backend : GuessCircuitCost.Backend N G (OwfCommit.V19PublicModel.Protocol I f))
    {H : HonestClocks} (honest : HonestAccounting D (OwfCommit.V19PublicModel.Protocol I f) H) :
    CertifiedArgument.Conclusion D U B.execution H (OwfCommit.V19PublicModel.Protocol I f) N backend.faithfulDilation
      (SourceSimulator.registerClock D backend.clock).time :=
  V19PublicRepairSchedule.argument I f D ((owf_iff M f).mpr hf)
    (reductions I f M B S.estimates S.honest S.hash S.width hf.outputLength S.constant S.growth S.compile) U C N backend honest

end
end OwfCommit.V19FiniteGateCompiler
