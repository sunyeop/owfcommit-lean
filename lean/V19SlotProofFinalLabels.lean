import V19FinishProofWire
import V19GaugeProofFinish

/-! The original repair and the checked read differ at the public
source test. Keep both labels explicit on the same opening record. -/
namespace OwfCommit.V19SlotProofFinalLabels

open ClassicalInteraction Matrix V19MotionProof V19PublicKey
open V19RecordProofSetup (installed)
open V19FinishProof (checkedSlot localWitness Works)
open V19GaugeProof.Bank (Factors up label active slotRepair)
open SourceStopExecution.Recorder (Record)
open NativeIHSource InteractiveHashing
open V19HeavyFreshTrial (Opened)
open V19HeavyValidOpenings (accepted index image)
open private OwfCommit.V19HeavyValidOpenings.valueAt from V19HeavyValidOpenings
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "S" => V19Grid.schedule I.wire f
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)
local notation "Seeds" => 2^V19SourceExtraction.fingerprintBits (d n) b
local notation "Idx" => V19ProtectedMiss.indicesAt n
local notation "Sites" => V19ProtectedMiss.sitesAt I f n
local notation "Fp" => (V19SourceExtraction.fingerprints (d n) b)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (ctx : PMF (Fin contexts)) (θ : Fin contexts)
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))
  (q : V19CHVWireOracle.Coordinate (installed G b).circuit)
  (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n)))

local notation "P" => V19OperationalPooledCHV.program X c j ctx
local notation "i" => (V19MarkedDecomposition.componentCopies S n c j)
local notation "J" => V19RecordProofNative.trial G b i q.1 q.2
local notation "L" => V19RecordProofNative.slot G b i q.1 q.2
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
      V19LoggedFingerprint.fingerprint (d n) b s (image I f n x site)) else none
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
    then some (OwfCommit.V19HeavyValidOpenings.valueAt I f n x p.site).2
    else none

theorem raw_label (r : Fin (Q).padded) (s : Fin Seeds) :
    (L).read r s = label J (original G b r s) := rfl

theorem read_label (r : Fin (Q).padded) (s : Fin Seeds) :
    (K).read r s = label J (selected G b c j ctx θ p τ r s) := rfl

theorem answer_label :
    V19FinishProof.answer K p.site (criterion G b c j ctx τ target) (localWitness G b c j p q) =
      label J (result G b c j ctx θ p τ target) := rfl

end
end OwfCommit.V19SlotProofFinalLabels
