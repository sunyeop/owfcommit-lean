import OwfCommit.Extraction.CandidateCheck.Wire
import OwfCommit.Recording.TrialSubspace.Finish

/-! The original repair and the checked read differ at the public
source test. Keep both labels explicit on the same opening record. -/
namespace OwfCommit.TrialWireFinalLabels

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

def criterion (z : Fin Idx) := decide (lookupIndex (P).index τ z = target)

def checked (o : Option (Opened I f n)) : Bool :=
  let x := o.bind id
  accepted I f n x && checkSource (P).format θ (P).index τ (index I f n x p.site)
    ((P).format.labelSeed θ (lookupIndex (P).index τ (index I f n x p.site)))
    (image I f n x p.site)

def original (r : Fin (Q).padded) (s : Fin Seeds) (o : Option (Opened I f n)) :
    Record Idx (2^b) :=
  let x := o.bind id
  if hit : r.val < Sites then
    let site : Fin Sites := ⟨r.val,hit⟩
    if accepted I f n x then some (index I f n x site,
      LoggedFingerprint.fingerprint (d n) b s (image I f n x site)) else none
  else none

def selected (r : Fin (Q).padded) (s : Fin Seeds) (o : Option (Opened I f n)) :
    Record Idx (2^b) :=
  let x := o.bind id
  if hit : r.val < Sites then
    let site : Fin Sites := ⟨r.val,hit⟩
    if checked G b c j ctx θ p τ o then some (index I f n x site,
      (P).format.fingerprint θ s (image I f n x site)) else none
  else none

def result (o : Option (Opened I f n)) : Option (Bits n) :=
  let x := o.bind id
  if checked G b c j ctx θ p τ o && criterion G b c j ctx τ target (index I f n x p.site)
    then some (OwfCommit.HeavyValidOpenings.valueAt I f n x p.site).2
    else none

theorem raw_label (r : Fin (Q).padded) (s : Fin Seeds) :
    (L).read r s = label J (original G b r s) := rfl

theorem read_label (r : Fin (Q).padded) (s : Fin Seeds) :
    (K).read r s = label J (selected G b c j ctx θ p τ r s) := rfl

theorem answer_label :
    CandidateCheck.answer K p.site (criterion G b c j ctx τ target) (localWitness G b c j p q) =
      label J (result G b c j ctx θ p τ target) := rfl

end
end OwfCommit.TrialWireFinalLabels
