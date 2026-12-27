import OwfCommit.Recording.TrialWires.FinalLabels
import OwfCommit.Recording.TrialWires.FinalCalibrate

/-! Specialize the two physical measurements to the completed
triangular transcript. The target criterion and witness follow the
same verified opening throughout the retained source. -/
namespace OwfCommit.TrialWireFinalWire

open ClassicalInteraction Matrix RepairOperation PublicHashKey
open RecorderControllerSetup (installed)
open CandidateCheck (checkedSlot localWitness Works)
open TrialSubspace.Bank (Factors up label active slotRepair)
open SourceStopExecution.Recorder (Record)
open NativeIHSource InteractiveHashing
open HeavyFreshTrial (Opened)
open HeavyValidOpenings (accepted index image)
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Seeds" => 2^TreeSourceExtraction.fingerprintBits (d n) b
local notation "Idx" => ProtectedMiss.indicesAt n
local notation "Sites" => ProtectedMiss.sitesAt I f n
local notation "Fp" => (TreeSourceExtraction.fingerprints (d n) b)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
  (q : CHVWireOracle.Coordinate (installed G b).circuit)
  (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n)))

local notation "P" => OperationalPooledCHV.program X c j ctx
local notation "i" => (MarkedDecomposition.componentCopies S n c j)
local notation "J" => RecorderControllerNative.trial G b i q.1 q.2
local notation "L" => RecorderControllerNative.slot G b i q.1 q.2
local notation "K" => checkedSlot G b c j ctx θ p τ q
local instance : Nonempty (Fin (Fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < Seeds; positivity⟩⟩

open TrialWireFinalLabels (criterion original selected result raw_label read_label answer_label)
open TrialWireFinalController (Pair program)
open TrialWireFinalCalibrate (Calibrated verified)
open TrialWireFinalRead (slice)
open UniformEstimateRepair (damage repair)
open TrialDilation (forward)
open TrialSubspace (duration source)
open HeavyWorkspaceSender (retainedLayout)
open private OwfCommit.HeavyPublicRecorder.trialPred from OwfCommit.Recording.HeavySources.PublicRecorder

abbrev bank := retainedLayout (G.trial none)
  (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1) G.rootRef

variable {v k : ℕ}

theorem works (A : Build (Q).T (Q).padded (Q).estimates Seeds v k)
    (C : Pair Idx (2^b) v k n (Q).estimates (Q).padded Seeds)
    (e : Fin G.circuit.memory ↪ Fin (2^v))
    (trial : Instrument (Opened I f n) G.circuit.memory)
    (E : Instrument (Option (Fin (Q).estimates)) G.circuit.memory)
    (accept : Fin (Q).estimates → Option (Fin (Q).estimates) → Bool)
    (trial_ok : Factors (bank G) trial J)
    (estimate_ok : Factors (bank G) E ((X).estimate i q.1 q.2))
    (fit : A.Fits) (meter : Exact e A.estimate A.estimateTime E)
    (clock : A.operationTime = duration C.fuel)
    (used : ∀ y r s, A.operation y r s = (source (C.first y r s).plan C.fuel).plan)
    (sameRepair : ∀ y r s, (X).repair i q.1 q.2 y r s =
      fun z => repair (active J ((X).estimate i q.1 q.2))
        (damage (forward J) ((L).read r s) z) (accept y) C.fuel)
    (endSlot : ∃ y r s, C.last = C.first y r s)
    (choice : C.target = criterion G b c j ctx τ target)
    (slots : Calibrated trial E C e (selected G b c j ctx θ p τ)
      (original G b) accept (result G b c j ctx θ p τ target)) :
    Works G b c j ctx θ p τ q target (slice e) (program A C) := by
  have eqRepair : ∀ y r s, (K).repair y r s =
      slotRepair J ((X).estimate i q.1 q.2) (original G b r s) (accept y) C.fuel := by
    intro y r s
    have hR := sameRepair y r s
    rw [raw_label] at hR
    exact hR
  have eqAnswer : CandidateCheck.answer K p.site C.target (localWitness G b c j p q) =
      label J (result G b c j ctx θ p τ target) := by
    rw [choice]
    exact answer_label G b c j ctx θ p τ q target
  have vfy := verified («L» := bank G) («J» := trial) («K» := J) (E := E)
    (I := ((X).estimate i q.1 q.2)) K p.site (localWitness G b c j p q) A C e
    (selected G b c j ctx θ p τ) (original G b) accept (result G b c j ctx θ p τ target)
    trial_ok estimate_ok fit meter clock used
    (read_label G b c j ctx θ p τ q) eqRepair eqAnswer endSlot slots
  let realizes := fun u : Fin Idx → Bool =>
    CandidateCheck.Verified J K ((X).estimate i q.1 q.2) p.site u (localWitness G b c j p q)
      (RecorderControllerSetup.inner G (slice e)) (program A C)
  exact Eq.mp (congrArg realizes choice) vfy

end
end OwfCommit.TrialWireFinalWire
