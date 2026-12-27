import OwfCommit.Recording.Estimates.OperationalSourceEstimate

/-! Finite CMSZ repair on the same post-uncompute state as the recorder's
coarse fingerprint measurement. -/
namespace OwfCommit.UniformEstimateRepair

open Matrix ClassicalInteraction ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder HeavySourceEstimate
open TrialDilation (forward init)
open scoped Classical Kronecker
noncomputable section

open private OwfCommit.GroupedRepair.select OwfCommit.GroupedRepair.select_star
  from OwfCommit.Recording.GroupedRepair
open private OwfCommit.RecorderInstrument.linearGate_branch from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyPublicRecorder.trialPred
  OwfCommit.HeavyPublicRecorder.padPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ} {Y : Type} [Fintype Y]

/-- Pull a given projector back through a coherent unitary. -/
def pull (U : unitaryGroup (Fin d) ℂ) (P : Projection d) : Projection d where
  op := (U : Operator d)ᴴ * P.op * (U : Operator d)
  adjoint := by simp [Matrix.conjTranspose_mul, P.adjoint, Matrix.mul_assoc]
  idem := by
    have inverse : (U : Operator d) * (U : Operator d)ᴴ = 1 := Unitary.coe_mul_star_self U
    calc
      _ = (U : Operator d)ᴴ * (P.op * ((U : Operator d) * (U : Operator d)ᴴ) * P.op) * (U : Operator d) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [inverse, Matrix.mul_one, P.idem]

variable (I : Instrument Y d)

private abbrev space := d * InstrumentDilation.workspace I

theorem init_iso : (init I)ᴴ * init I = 1 := by
  have coh := InstrumentDilation.embed_isometry I
  rw [← TrialDilation.forward_initialized, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((forward I : Operator (space I))ᴴ),
    show (forward I : Operator (space I))ᴴ * (forward I : Operator (space I)) = 1 from
      Unitary.coe_star_mul_self (forward I), Matrix.one_mul] at coh
  exact coh

/-- The good-value test is performed coherently, using the existing
estimator's own outcome register, including its exact label encoding. -/
def good (predicate : Y → Bool) : Projection (space I) :=
  pull (forward I) ⟨TrialDilation.projector I predicate,
    TrialDilation.projector_hermitian I predicate, TrialDilation.projector_idempotent I predicate⟩

/-- The good-value projector uses exactly the accepted effects of the
estimator on its initialized workspace. -/
theorem good_compression (predicate : Y → Bool) :
    (init I)ᴴ * ((good I predicate).op * init I) =
      ∑ y, if predicate y then TrialDilation.effect I y else 0 := by
  rw [← TrialDilation.compress_projector, ← TrialDilation.forward_initialized]
  simp only [good, pull, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Test the observed damage bin and the blank repair ancilla together. -/
def observed (P : Projection d) : Projection (space I) where
  op := init I * P.op * (init I)ᴴ
  adjoint := by simp [Matrix.conjTranspose_mul,P.adjoint,Matrix.mul_assoc]
  idem := by
    calc
      _ = init I * (P.op * ((init I)ᴴ * init I) * P.op) * (init I)ᴴ := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [init_iso, Matrix.mul_one, P.idem]

theorem observed_on_initialized (P : Projection d) : (observed I P).op * init I = init I * P.op := by
  change (init I * P.op * (init I)ᴴ) * init I = _
  rw [Matrix.mul_assoc (init I * P.op), init_iso, Matrix.mul_one]

/-- Use the source recorder's basis decoder with the slot and seed fixed.
The observed coarse projector acts after reversing the lookahead. -/
def damage (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y) : Projection d :=
  pull U ⟨OwfCommit.GroupedRepair.select read y, OwfCommit.GroupedRepair.select_star read y,
    by
      unfold OwfCommit.GroupedRepair.select
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases h : read i = y <;> simp [h]⟩

theorem damage_branch (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y) (ρ : Operator d) :
    branchOperator (GroupedRepair.measure U read) y ρ = (damage U read y).op * ρ * (damage U read y).op := by
  change (∑ _ : Fin 1, (damage U read y).op * ρ * (damage U read y).opᴴ) = _
  rw [Fintype.sum_unique, (damage U read y).adjoint]

/-- The full unnormalized branch is the actual rotate, coarse read and
reverse. The equality preserves all correlations with a reference. -/
theorem damage_reversed (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y)
    {r : ℕ} (ρ : JointOperator d r) :
    (reverseGate U).branch () ((Quantum.measure read).branch y ((applyGate U).branch () ρ)) =
      (GroupedRepair.measure U read).branch y ρ := by
  let V := extendReference d r (U : Operator d)
  let S := extendReference d r (OwfCommit.GroupedRepair.select read y)
  have measured (σ : JointOperator d r) : (Quantum.measure read).branch y σ = S * σ * Sᴴ := by
    change (∑ _ : Fin 1, S * σ * Sᴴ) = _
    exact Fintype.sum_unique _
  have extend_mul (M N : Operator d) :
      extendReference d r (M*N) = extendReference d r M * extendReference d r N := by
    change (M*N) ⊗ₖ (1 : Operator r) = (M ⊗ₖ (1 : Operator r)) * (N ⊗ₖ (1 : Operator r))
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have extend_adj (M : Operator d) : extendReference d r Mᴴ = (extendReference d r M)ᴴ := by
    change Mᴴ ⊗ₖ (1 : Operator r) = (M ⊗ₖ (1 : Operator r))ᴴ
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have rotated : extendReference d r (GroupedRepair.projector U read y) = Vᴴ * S * V := by
    rw [GroupedRepair.projector, extend_mul, extend_mul, extend_adj]
  rw [GroupedRepair.measure_branch, applyGate, reverseGate,
    OwfCommit.RecorderInstrument.linearGate_branch, measured, OwfCommit.RecorderInstrument.linearGate_branch]
  change (extendReference d r (U : Operator d)ᴴ) * (S * (V * ρ * Vᴴ) * Sᴴ) *
      (extendReference d r (U : Operator d)ᴴ)ᴴ = _
  rw [extend_adj, rotated]
  simp only [V, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- First test the good-value projector. On failure alternate the observed
bin and good-value projectors, with at most `fuel` full pairs. -/
def restoreWork (P Q : Projection d) (fuel : ℕ) : Instrument Unit d :=
  InstrumentComposition.thenBranch P.instrument (cleanup Q P fuel)

/-- A total state-returning channel always emits the live flag. -/
def live (J : Instrument Unit d) : Instrument Bool d where
  rank b := if b then J.rank () else 0
  kraus
    | true, k => J.kraus () k
    | false, k => Fin.elim0 k
  complete := by
    rw [Fintype.sum_bool]
    change (∑ k : Fin (J.rank ()), (J.kraus () k)ᴴ * J.kraus () k) + (∑ _ : Fin 0, _) = 1
    have empty (f : Fin 0 → Operator d) : ∑ k, f k = 0 := by simp
    rw [empty, add_zero]
    simpa only [Fintype.sum_unique] using J.complete

/-- Implement the bounded physical state repair. The final forward gate
and discard also run when the next attempt would exceed the cutoff. -/
def repair (P : Projection d) (predicate : Y → Bool) (fuel : ℕ) : Instrument Bool d :=
  live
    (surround (OutputChannel.discard d (InstrumentDilation.workspace I)) (init I) (init_iso I)
      (InstrumentComposition.thenBranch (restoreWork (good I predicate) (observed I P) fuel)
        (fun _ => applyGate (forward I))))

/-- CMSZ repair returns a state even at the cutoff; it never sets the
recorder's failure bit merely because the target projector was not reached. -/
theorem false_branch (P : Projection d) (predicate : Y → Bool) (fuel : ℕ) (ρ : Operator d) :
    branchOperator (repair I P predicate fuel) false ρ = 0 := by
  change (∑ k : Fin 0, _) = _
  exact Finset.sum_empty

section Source

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

/-- One actual repair operation for the slot and seed selected by the
recorder. The label `none` remains a full coarse bin. -/
def sourceRepair (score : Option (Fin estimates) → ℝ) (tolerance : ℝ) (fuel : ℕ)
    (e : Fin estimates) (slot : Fin padded) (seed : Fin seeds) (z : Record indices fingerprints) : Instrument Bool d :=
  repair R.estimate (damage R.lookahead (R.read slot seed) z)
    (fun next => decide (|score next-score (some e)| ≤ tolerance)) fuel

theorem sourceRepair_total (score : Option (Fin estimates) → ℝ) (tolerance : ℝ) (fuel : ℕ)
    (e : Fin estimates) (slot : Fin padded) (seed : Fin seeds) (z : Record indices fingerprints) (ρ : State d) :
    Quantum.law (sourceRepair R score tolerance fuel e slot seed z) ρ false = 0 := by
  rw [Quantum.law_apply, ← branchOperator, sourceRepair, false_branch, Matrix.trace_zero, Complex.zero_re,
    ENNReal.ofReal_zero]

end Source

section Native

open PublicHashKey NativeSenderOpening HeavyWorkspaceSender

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
variable (normal : (A I f).normal n = true) (sign : Bool) (pairs b padded : ℕ)

variable (J : Instrument (HeavyFreshTrial.Opened I f n) C.memory)
private abbrev localDim := C.memory * InstrumentDilation.workspace J

private def localOperations (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :=
  { HeavyCyclicOperations.single I f C n b (padded := padded) (estimates := 2*(pairs+1)+1)
      J (fun _ _ _ _ => TrialDilation.halt true (localDim I f C n J)) with
    estimate := instrument (Layout.product C.memory (InstrumentDilation.workspace J))
      (HeavyInstalledEstimate.estimateAt I f C n normal sign pairs i t ctrl) }

/-- The local repair for an actual source lookahead slot, using the native
estimate lifted to the sender and that slot. Spectator slots can stay
entangled, since the recorder lifts this local operation to the shared bank. -/
def nativeLocal (N : ℕ) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :
    HeavyCyclicOperations.Repair (d := d) n b (padded := padded) (estimates := 2*(pairs+1)+1)
      (localDim I f C n J) :=
  sourceRepair (localOperations I f C n normal sign pairs b padded J i t ctrl)
    (HeavyInstalledEstimate.rawValue pairs) (PublicRepairSchedule.η N/2) N

/-- The native conditional repair always returns a live state, also for
the failure bin and when the finite alternation reaches its cutoff. -/
theorem nativeLocal_total (N : ℕ) (i : Copy I f n) (t : Transcript) (ctrl : C.Control)
    (e : Fin (2*(pairs+1)+1)) (slot : Fin padded)
    (seed : Fin (2^TreeSourceExtraction.fingerprintBits (d n) b))
    (z : Record (ProtectedMiss.indicesAt n) (2^b)) (ρ : State (localDim I f C n J)) :
    Quantum.law (nativeLocal I f C n normal sign pairs b padded J N i t ctrl e slot seed z) ρ false = 0 :=
  sourceRepair_total ..

end Native

section Schedule

open PublicHashKey NativeSenderOpening

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true)
  (L : InstrumentReflection.Implementation C) (sign : Bool) (pairs k b : ℕ)
  {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (blank : Fin C.memory)

/-- A repair family of precisely the input type used by the scheduled
physical recorder. It uses the actual native lookahead at each public
prefix, with no stipulation about the supplied root trial. -/
def nativeFamily (N : ℕ) :
    HeavyOperationalRecorder.SourceRepair I f C n normal L sign factory blank k b (2*(pairs+1)+1) :=
  fun i t ctrl =>
    let J := HeavySharedRecorder.instrument I f C n normal factory
      (OwfCommit.PublicModel.positive I f normal) L sign blank
      (OwfCommit.HeavyPublicRecorder.trialPred I f n k+1) i t ctrl
    nativeLocal I f C n normal sign pairs b (OwfCommit.HeavyPublicRecorder.padPred I f n+1) J N i t ctrl

end Schedule

namespace Installed

open PublicHashKey

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d} {n : ℕ}
  {normal : (A I f).normal n = true} {sign : Bool} {k b pairs : ℕ}
  (X : OperationalSourceEstimate.Input I f n normal sign k b pairs)

/-- Install CMSZ repair at the exact public cutoff of this native recorder. -/
def useNativeRepair : OperationalSourceEstimate.Input I f n normal sign k b pairs :=
  let N := PublicRepairSchedule.nativeCutoff X.native.recorder k
  { X with repair := nativeFamily I f X.circuit n normal X.reflects sign pairs k b X.factory X.blank N }

/-- The cutoff depends on the public counts and remains the same when
the repaired execution uses the concrete gate. -/
theorem useNativeRepair_cutoff : PublicRepairSchedule.nativeCutoff (useNativeRepair X).native.recorder k =
    PublicRepairSchedule.nativeCutoff X.native.recorder k := rfl

local notation "Q" => OperationalPooledCHV.Native.recorder
  (OperationalSourceEstimate.Input.native (useNativeRepair X))

/-- The shared-bank lift and the following rotation keep the native
repair total, including on input entangled with earlier slots. -/
theorem installedRepair_total (i : Copy I f n) (t : Transcript) (ctrl : X.circuit.Control)
    (e : Fin (Q).estimates) (slot : Fin (Q).padded) (seed : Fin (2^TreeSourceExtraction.fingerprintBits (d n) b))
    (z : Record (ProtectedMiss.indicesAt n) (2^b)) (ρ : State (Q).circuit.memory) :
    Quantum.law (((Q).ops i t ctrl).repair e slot seed z) ρ false = 0 := by
  rw [Quantum.law_apply]
  have noFalse : branchOperator (((Q).ops i t ctrl).repair e slot seed z) false ρ.density = 0 := by
    change (∑ j : Fin 0, _) = _
    exact Finset.sum_empty
  rw [← branchOperator, noFalse, Matrix.trace_zero, Complex.zero_re, ENNReal.ofReal_zero]

end Installed
end
end OwfCommit.UniformEstimateRepair
