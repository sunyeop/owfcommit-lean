import V19UniformEstimateActive

/-! Apply the analytic CMSZ repair theorem to the matched finite active
operation, after the exact removal of the spectator slots. -/
namespace OwfCommit.V19UniformEstimateActiveCMSZ

open ClassicalInteraction NativeSenderOpening ProverInstruments
open SourceStopExecution SourceStopExecution.Recorder SourceRepairCost V19HeavySourceRepairLaw
open V19PublicKey V19HeavyInstalledEstimate V19UniformEstimateActive V19UniformEstimateRepair
open V19PublicRepairSchedule (δ η failure nativeCutoff sourceBins sourceBins_eq)
open V19HeavySourceEstimate.FixedSeed
open scoped Classical
noncomputable section

open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19UniformEstimateRepair.localOperations from V19UniformEstimateRepair
open private OwfCommit.V19UniformEstimateSpectator.atPrefix from V19UniformEstimateSpectator
open private OwfCommit.V19UniformEstimateActive.localLayout OwfCommit.V19UniformEstimateActive.localDim
  from V19UniformEstimateActive

set_option allowUnsafeReducibility true in
attribute [local irreducible] Quantum.law repeatLaw eventProb terminalPair repairedPairSeed

/-- CMSZ 4.10 on a finite estimate, the complete coarse projective read,
and the specified bounded repair channel. The estimate has no abort
label. The projective read includes every failure-bin probability. -/
def AnalyticRepair (N : ℕ) : Prop :=
  ∀ {m sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
    (R : Operations sites padded m estimates seeds indices fingerprints Image)
    (score : Option (Fin estimates) → ℝ) (slot : Fin padded) (seed : Fin seeds),
    0 < N →
    Function.Injective (fun e => score (some e)) →
    (∀ ρ, Quantum.law R.estimate ρ none = 0) →
    (∀ ρ, eventProb (terminalPair R ⟨true,ρ⟩)
      (fun a => η N/2 < |score a.1-score a.2|) ≤ δ N) →
    (∀ e z, R.repair e slot seed z = sourceRepair R score (η N/2) N e slot seed z) →
    ∀ ρ, eventProb (repairedPairSeed R ⟨true,ρ⟩ slot seed)
      (fun a => η N < |score a.1-score a.2|) ≤ failure (Fintype.card (Record indices fingerprints)) N

private theorem rawValue_inj (pairs : ℕ) : Function.Injective
    (fun i : Fin (2*(pairs+1)+1) => rawValue pairs (some i)) := by
  intro i j same
  have den : (((2*(pairs+1) : ℕ) : ℝ)) ≠ 0 := by positivity
  apply Fin.ext
  have recovered : (i.val : ℝ) = (j.val : ℝ) := by
    unfold rawValue V19HeavySourceEstimate.value at same
    field_simp [den] at same
    linarith only [same]
  exact_mod_cast recovered

variable {len : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily len} {n : ℕ}
  {normal : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {k b pairs : ℕ}
  (X : V19OperationalSourceEstimate.Input I f n normal sign k b pairs)

private abbrev Copy := Fin ((V19Grid.schedule I.wire f).copies.count n)
local notation "Q" => V19OperationalPooledCHV.Native.recorder (V19OperationalSourceEstimate.Input.native X)
local notation "N" => nativeCutoff (Q) k

/-- This is the gate identity checked by the local compiler, at the
actual public cutoff and with the unchanged source decoder. -/
abbrev Installed : Prop :=
  X.repair = nativeFamily I f X.circuit n normal X.reflects sign pairs k b X.factory X.blank N

private theorem repair_congr {m sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
    (A B : Operations sites padded m estimates seeds indices fingerprints Image)
    (score : Option (Fin estimates) → ℝ) (tol : ℝ) (cut : ℕ) (e : Fin estimates) (slot : Fin padded)
    (seed : Fin seeds) (z : Record indices fingerprints)
    (est : A.estimate = B.estimate) (forward : A.lookahead = B.lookahead) (read : A.read slot seed = B.read slot seed) :
    sourceRepair A score tol cut e slot seed z = sourceRepair B score tol cut e slot seed z := by
  unfold sourceRepair
  rw [est, forward, read]

theorem installedSourceRepair (installed : Installed X)
    (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (e : Fin (2*(pairs+1)+1)) (slot : Fin (Q).padded)
    (seed : Fin (2^V19SourceExtraction.fingerprintBits (len n) b)) (z : Record (V19ProtectedMiss.indicesAt n) (2^b)) :
    (sourceOperations X i t ctrl).repair e slot seed z =
      sourceRepair (sourceOperations X i t ctrl) (rawValue pairs) (η N/2) N e slot seed z := by
  let J := OwfCommit.V19UniformEstimateSpectator.atPrefix X i t ctrl
  let A := OwfCommit.V19UniformEstimateRepair.localOperations I f X.circuit n normal sign pairs b (Q).padded J i t ctrl
  let B := sourceOperations X i t ctrl
  let read (r : V19HeavyOperationalRecorder.SourceRepair I f X.circuit n normal X.reflects sign
      X.factory X.blank k b (2*(pairs+1)+1)) := r i t ctrl e slot seed z
  change X.repair i t ctrl e slot seed z = _
  calc
    _ = sourceRepair A (rawValue pairs) (η N/2) N e slot seed z := congrArg read installed
    _ = _ := repair_congr A B (rawValue pairs) (η N/2) N e slot seed z rfl rfl rfl

private theorem source_total (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (ρ : State (OwfCommit.V19UniformEstimateActive.localDim (OwfCommit.V19UniformEstimateSpectator.atPrefix X i t ctrl))) :
    Quantum.law (sourceOperations X i t ctrl).estimate ρ none = 0 := by
  let L := OwfCommit.V19UniformEstimateActive.localLayout (OwfCommit.V19UniformEstimateSpectator.atPrefix X i t ctrl)
  have law := V19HeavyWorkspaceContinuation.law_lift L (X.native.estimate i t ctrl) ρ
  exact (congrArg (fun p => p none) law).trans (V19HeavySourceEstimate.estimator_total _ _ _)

abbrev AnalyticRepeat (m prec : ℕ) : Prop :=
  ∀ (G : V19PhysicalReadout.Dilation m) (ρ : State m),
    eventProb (repeatLaw (V19HeavySourceEstimate.estimator G (V19UniformEstimateCutoff.pairs prec)) ρ)
      (fun a => η prec/2 < |rawValue (V19UniformEstimateCutoff.pairs prec) a.1 -
        rawValue (V19UniformEstimateCutoff.pairs prec) a.2|) ≤ V19UniformEstimateSpectator.repeatEnvelope prec

private theorem repeat_at_cutoff {m p prec : ℕ} (G : V19PhysicalReadout.Dilation m) (positive : 0 < prec)
    (count : p = V19UniformEstimateCutoff.pairs prec) (repeat_bound : AnalyticRepeat m prec) (ρ : State m) :
    eventProb (repeatLaw (V19HeavySourceEstimate.estimator G p) ρ)
      (fun a => η prec/2 < |rawValue p a.1-rawValue p a.2|) ≤ δ prec := by
  subst p
  exact (repeat_bound G ρ).trans (V19UniformEstimateCutoff.total prec positive)

private theorem repeat_at_prefix (C : Circuit) (i : Copy (I := I) (f := f) (n := n))
    (t : Transcript) (ctrl : C.Control) (p prec : ℕ) (positive : 0 < prec)
    (count : p = V19UniformEstimateCutoff.pairs prec) (repeat_bound : AnalyticRepeat C.memory prec)
    (ρ : State C.memory) :
    eventProb (repeatLaw (estimateAt I f C n normal sign p i t ctrl) ρ)
      (fun a => η prec/2 < |rawValue p a.1-rawValue p a.2|) ≤ δ prec := by
  unfold estimateAt V19HeavySourceEstimate.Native.sourceEstimate
  exact repeat_at_cutoff (p := p) (prec := prec) _ positive count repeat_bound ρ

private theorem native_small_repeat (count : pairs = V19UniformEstimateCutoff.nativePairs (Q) k)
    (repeat_bound : AnalyticRepeat X.circuit.memory N)
    (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control) (ρ : State X.circuit.memory) :
    eventProb (repeatLaw (X.native.estimate i t ctrl) ρ)
      (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N := by
  change eventProb (repeatLaw (estimateAt I f X.circuit n normal sign pairs i t ctrl) ρ)
    (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N
  exact repeat_at_prefix (normal := normal) (sign := sign) X.circuit i t ctrl pairs N
    (V19UniformEstimateCutoff.native_positive (Q) k) count repeat_bound ρ

private theorem active_repeat (count : pairs = V19UniformEstimateCutoff.nativePairs (Q) k)
    (repeat_bound : AnalyticRepeat X.circuit.memory N)
    (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (state : State (OwfCommit.V19UniformEstimateActive.localDim
      (OwfCommit.V19UniformEstimateSpectator.atPrefix X i t ctrl))) :
    eventProb (terminalPair (sourceOperations X i t ctrl) ⟨true,state⟩)
      (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|) ≤ δ N := by
  let J := OwfCommit.V19UniformEstimateSpectator.atPrefix X i t ctrl
  let r := (OwfCommit.V19UniformEstimateActive.localLayout J).reducedState state
  let B (μ : PMF (Label (2*(pairs+1)+1) × Label (2*(pairs+1)+1))) : ℝ :=
    eventProb μ (fun a => η N/2 < |rawValue pairs a.1-rawValue pairs a.2|)
  have same : terminalPair (sourceOperations X i t ctrl) ⟨true,state⟩ = repeatLaw (X.native.estimate i t ctrl) r :=
    source_repeat X i t ctrl state
  exact (congrArg B same).le.trans (native_small_repeat X count repeat_bound i t ctrl r)

theorem unshifted_tail (installed : Installed X) (count : pairs = V19UniformEstimateCutoff.nativePairs (Q) k)
    (repeat_bound : AnalyticRepeat X.circuit.memory N) (repair_bound : AnalyticRepair N)
    (i : Copy (I := I) (f := f) (n := n)) (t : Transcript) (ctrl : X.circuit.Control)
    (ρ : State (Q).circuit.memory) (slot : Fin (Q).padded) (seed : Fin (2^V19SourceExtraction.fingerprintBits (len n) b)) :
    eventProb (repairedPairSeed (V19UniformEstimateSpectator.beforeRotation X i t ctrl) ⟨true,ρ⟩ slot seed)
      (fun a => η N < |rawValue pairs a.1-rawValue pairs a.2|) ≤ failure (sourceBins (Q)) N := by
  let R := sourceOperations X i t ctrl
  have localBound := repair_bound R (rawValue pairs) slot seed
    (V19UniformEstimateCutoff.native_positive (Q) k) (rawValue_inj pairs)
    (source_total X i t ctrl) (active_repeat X count repeat_bound i t ctrl)
    (fun e z => installedSourceRepair X installed i t ctrl e slot seed z)
    ((sourceLayout X i t ctrl).reducedState ρ)
  have pair := native_unshifted_pair X i t ctrl ρ slot seed
  have bins := congrArg (fun q : ℕ => failure q N) (sourceBins_eq (Q))
  let B (μ : PMF (Label (2*(pairs+1)+1) × Label (2*(pairs+1)+1))) : ℝ :=
    eventProb μ (fun a => η N < |rawValue pairs a.1-rawValue pairs a.2|)
  exact (congrArg B pair).le.trans (localBound.trans_eq bins)

/-- The supported source estimate and repair tails for the concrete gate
family follow from the analytic repeat and state-repair lemmas. -/
theorem sourceTails (installed : Installed X) (count : pairs = V19UniformEstimateCutoff.nativePairs (Q) k)
    (repeat_bound : AnalyticRepeat X.circuit.memory N) (repair_bound : AnalyticRepair N) : X.SourceTails := by
  refine V19UniformEstimateSpectator.sourceTails X count repeat_bound ?_
  intro c j p _ ρ slot seed
  let i := V19MarkedDecomposition.componentCopies (V19Grid.schedule I.wire f) n c j
  exact unshifted_tail X installed count repeat_bound repair_bound i p.transcript p.control ρ slot seed

end
end OwfCommit.V19UniformEstimateActiveCMSZ
