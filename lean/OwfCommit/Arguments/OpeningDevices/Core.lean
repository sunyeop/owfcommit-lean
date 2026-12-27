import OwfCommit.Arguments.OpeningDevices.API
import OwfCommit.Arguments.OpeningDevices.Hardware
import OwfCommit.Arguments.OpeningDevices.Sizes
import OwfCommit.Extraction.CandidateCheck.Label
import OwfCommit.Recording.SourceMeter.Core
import OwfCommit.Recording.TrialWires.FinalWire
import OwfCommit.Recording.ParentCircuit.Basic

/-! Certificates of the three compiled devices. -/
namespace OwfCommit.OpeningDevice

open ClassicalInteraction PublicHashKey RecorderControllerConcrete
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open TrialWireValid (start)
open ResponseSamplerLink (Final)
open ResponseSamplerData (Access Serves)
open RecorderControllerBudget (Budget)
open HonestSuffixCode (Point point)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open ProtectedMiss (sitesAt)
open SenderMachine (width)
open OperationalPooledCHV NativeIHSource InteractiveHashing
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmHistory (History)
open ChoiceCircuitCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  PublicModelSchedule.trials RepairOperation.ipull TrialSubspace.Bank.Factors


open TreeSourceExtraction (fingerprintBits)
open ProtectedMiss (indicesAt)
open WordAlgorithmMul
open RecorderControllerProgram (Devices Generates Allocation)
open FiniteGateSet (basis)
open CandidateCheck (checkedRead fullAnswer)
open ResponseSamplerLabel (code)
open HeavyFreshTrial (Opened)
open TrialSubspace (sourceAccept Same)
open TrialSubspace.Bank (Factors)
open AdaptiveTrialData (Tagged)
open HeavySourceEstimate (estimator)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : SenderMachine.Program} {sign : Bool} {a : ℕ}
    {X : Type} {r n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

abbrev sender (A : SenderMachine.Program) (n : X → ℕ) := fun x => width A (n x)
abbrev seeds (d : ℕ → ℕ) (n b : X → ℕ) := fun x => fingerprintBits (d (n x)) (b x)
abbrev padded := fun x => (installed (D x).G (b x)).padded
abbrev attempts := fun x => (D x).rounds
abbrev digitsOf := fun x => (D x).pairs
abbrev repairTime := fun x => (D x).fuel
abbrev Slots (L : X → ℕ) := Slot L (count (digitsOf D)) (padded D) (seeds d n b)
abbrev Systems (L : X → ℕ) := Hardware (sender A n) n b L (digitsOf D) (padded D) (seeds d n b)

def targetAt (x : X) (v : Fin (indicesAt (n x))) :=
  decide (lookupIndex (basis (output (n x) 0)).symm (D x).tape v = (D x).target)

def fields (z : Slots D L) :=
  let x := z.query.x
  let R := D x
  jointCode (code (n x) (b x))
    (ResponseSamplerLabel.read I f (n x) (b x) z.site z.seed)
    (checkedRead R.G (b x) R.c R.j R.pick R.tape z.site z.seed)
    (fullAnswer R.G (b x) R.c R.j R.pick R.tape R.target)

open Matrix
open TrialWireFinalWire (bank)
open HeavySourceEstimate.Native (sourceGuessEffect)
open HeavyInstalledEstimate (component)

structure Certified (B : Systems D L) : Prop where
  guess : ∀ y : Query L,
    (B.guess y).dilation.initᴴ * (B.guess y).dilation.accept * (B.guess y).dilation.init =
      sourceGuessEffect I f (D y.x).G.circuit (n y.x) (D y.x).normal
        (component I f (n y.x) (D y.x).copy) (D y.x).copy sign y.val.1 y.val.2
  trial : ∀ z : Slots D L, ∃ J,
    Factors (bank (D z.query.x).G) J
      (RecorderControllerNative.trial (D z.query.x).G (b z.query.x)
        (D z.query.x).copy z.query.val.1 z.query.val.2) ∧
    Tagged (B.trial z) rfl J (fields D z)
  test : ∀ z : Slots D L, ∃ J,
    Same J (estimator (B.guess z.query).dilation (D z.query.x).pairs) ∧
    Tagged (B.test z) rfl J
      (fun v _ => sourceAccept (D z.query.x).pairs (D z.query.x).fuel z.value v)

abbrev Counts (D : ∀ x, Task I f A sign a (n x) (b x)) (r : X → ℕ) (u : X → Word) :=
  Sizes r u (fun x => (D x).G) b

def Tiny (L : X → ℕ) :=
  ∀ x q, (point q).length ≤ L x →
    ParentCircuit.limit A I f (n x) (D x).normal (D x).copy q.1 q.2 ≤ 2^(n x)

end
end OwfCommit.OpeningDevice
