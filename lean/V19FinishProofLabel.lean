import V19FinishProofWire
import V19ResponderProofLabel

/-! Verification of a measured label uses exactly the selected IH
site. Other tape positions still select their own coarse records. -/


namespace OwfCommit.V19FinishProof
open ClassicalInteraction Matrix V19FlowProofPlan V19ResponderProofLocal
open V19MotionProof
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option Elab.async false
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19RecordProofSetup V19RecordProofNative V19PublicKey
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19HeavyValidOpenings
open private OwfCommit.V19HeavyValidOpenings.valueAt from V19HeavyValidOpenings
open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : V19RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)


open V19ResponderProofLabel (Reading Seed)
open V19HeavyFreshTrial (Opened)

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
  (p : Choice (installed G b).T (V19ProtectedMiss.sitesAt I f n) (installed G b).padded)
  (τ : PublicTranscript (V19SourceExtraction.pivots n (d n)) (V19Parameters.output n 0))

local notation "X" => (((G.setup b).input b).native)
local notation "P" => V19OperationalPooledCHV.program X c j (PMF.pure (0 : Fin 1))

def allowed (v : Fin (V19ProtectedMiss.indicesAt n)) (y : Bits (d n)) :=
  checkSource (P).format 0 (P).index τ v
    ((P).format.labelSeed 0 (lookupIndex (P).index τ v)) y

def verifiedLabel (z : Option (Opened I f n)) :=
  accepted I f n (z.bind id) &&
    allowed G b c j τ (index I f n (z.bind id) p.site) (image I f n (z.bind id) p.site)

def checkedRead (s : Fin (installed G b).padded) (g : Seed (d n) b)
    (z : Option (Opened I f n)) : Reading n b :=
  if h' : s.val < V19ProtectedMiss.sitesAt I f n then
    let site := (⟨s.val,h'⟩ : Fin (V19ProtectedMiss.sitesAt I f n))
    if verifiedLabel G b c j p τ z then some (index I f n (z.bind id) site,
      (P).format.fingerprint 0 g (image I f n (z.bind id) site))
    else none
  else none

def fullAnswer (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n)))
    (z : Option (Opened I f n)) : Option (Bits n) :=
  if verifiedLabel G b c j p τ z &&
    decide (lookupIndex (P).index τ (index I f n (z.bind id) p.site) = target) then
    some (OwfCommit.V19HeavyValidOpenings.valueAt I f n (z.bind id) p.site).2
  else none

theorem checkedRead_none (s : Fin (installed G b).padded) (g : Seed (d n) b) :
    checkedRead G b c j p τ s g none = none := by
  unfold checkedRead
  split <;> rfl

theorem fullAnswer_none (target : Bits (V19Parameters.output n 0+V19SourceExtraction.pivots n (d n))) :
    fullAnswer G b c j p τ target none = none := rfl

theorem coarse (s : Fin (installed G b).padded) (g : Seed (d n) b)
    (z : Option (Opened I f n)) :
    checkedRead G b c j p τ s g z =
      if allowed G b c j τ (index I f n (z.bind id) p.site) (image I f n (z.bind id) p.site)
      then V19ResponderProofLabel.read I f n b s g z else none := by
  unfold checkedRead V19ResponderProofLabel.read verifiedLabel
  by_cases a' : allowed G b c j τ (index I f n (z.bind id) p.site)
      (image I f n (z.bind id) p.site) = true
  · simp only [a',Bool.and_true,ite_true]
    rfl
  · have off := Bool.eq_false_iff.mpr a'
    simp only [off,Bool.and_false,Bool.false_eq_true,ite_false]
    split <;> rfl

end
end OwfCommit.V19FinishProof
