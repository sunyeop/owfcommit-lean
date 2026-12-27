import OwfCommit.Extraction.CandidateCheck.Wire
import OwfCommit.Recording.ResponseSampler.Label

/-! Verification of a measured label uses exactly the selected IH
site. Other tape positions still select their own coarse records. -/


namespace OwfCommit.CandidateCheck
open ClassicalInteraction Matrix MeasuredProgramPlan ResponseSamplerLocal
open RepairOperation
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open RecorderControllerSetup RecorderControllerNative PublicHashKey
open OperationalPooledCHV NativeIHSource InteractiveHashing
open HeavyValidOpenings
open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut

attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)


open ResponseSamplerLabel (Reading Seed)
open HeavyFreshTrial (Opened)

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (p : Choice (installed G b).T (ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))

local notation "X" => (((G.setup b).input b).native)
local notation "P" => OperationalPooledCHV.program X c j (PMF.pure (0 : Fin 1))

def allowed (v : Fin (ProtectedMiss.indicesAt n)) (y : Bits (d n)) :=
  checkSource (P).format 0 (P).index τ v
    ((P).format.labelSeed 0 (lookupIndex (P).index τ v)) y

def verifiedLabel (z : Option (Opened I f n)) :=
  accepted I f n (z.bind id) &&
    allowed G b c j τ (index I f n (z.bind id) p.site) (image I f n (z.bind id) p.site)

def checkedRead (s : Fin (installed G b).padded) (g : Seed (d n) b)
    (z : Option (Opened I f n)) : Reading n b :=
  if h' : s.val < ProtectedMiss.sitesAt I f n then
    let site := (⟨s.val,h'⟩ : Fin (ProtectedMiss.sitesAt I f n))
    if verifiedLabel G b c j p τ z then some (index I f n (z.bind id) site,
      (P).format.fingerprint 0 g (image I f n (z.bind id) site))
    else none
  else none

def fullAnswer (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n)))
    (z : Option (Opened I f n)) : Option (Bits n) :=
  if verifiedLabel G b c j p τ z &&
    decide (lookupIndex (P).index τ (index I f n (z.bind id) p.site) = target) then
    some (OwfCommit.HeavyValidOpenings.valueAt I f n (z.bind id) p.site).2
  else none

theorem checkedRead_none (s : Fin (installed G b).padded) (g : Seed (d n) b) :
    checkedRead G b c j p τ s g none = none := by
  unfold checkedRead
  split <;> rfl

theorem fullAnswer_none (target : Bits (ThresholdParameters.output n 0+TreeSourceExtraction.pivots n (d n))) :
    fullAnswer G b c j p τ target none = none := rfl

theorem coarse (s : Fin (installed G b).padded) (g : Seed (d n) b)
    (z : Option (Opened I f n)) :
    checkedRead G b c j p τ s g z =
      if allowed G b c j τ (index I f n (z.bind id) p.site) (image I f n (z.bind id) p.site)
      then ResponseSamplerLabel.read I f n b s g z else none := by
  unfold checkedRead ResponseSamplerLabel.read verifiedLabel
  by_cases a' : allowed G b c j τ (index I f n (z.bind id) p.site)
      (image I f n (z.bind id) p.site) = true
  · simp only [a',Bool.and_true,ite_true]
    rfl
  · have off := Bool.eq_false_iff.mpr a'
    simp only [off,Bool.and_false,Bool.false_eq_true,ite_false]
    split <;> rfl

end
end OwfCommit.CandidateCheck
