import V19FinalProofAPI
import V19FinalProofHardware
import V19FinalProofSizes
import V19FinishProofLabel
import V19MeterProofCore
import V19SlotProofFinalWire
import V19ParentProof

/-! Certificates of the three compiled devices. -/
namespace OwfCommit.V19FinalProof

open ClassicalInteraction V19PublicKey V19RecordProofConcrete
open V19FlowProofPlan (Plan Bounded)
open V19FlowProofSpec (record)
open V19RecordProofSetup (installed rel)
open V19RecordProofNative (slice)
open V19SlotProofValid (start)
open V19ResponderProofLink (Final)
open V19ResponderProofData (Access Serves)
open V19RecordProofBudget (Budget)
open V19TailProofCode (Point point)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19ProtectedMiss (sitesAt)
open V19UniformSender (width)
open V19OperationalPooledCHV NativeIHSource InteractiveHashing
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19PickProofCodec (save)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19FiniteGateCompiler.precision
  V19PublicModelSchedule.trials V19MotionProof.ipull V19GaugeProof.Bank.Factors


open V19SourceExtraction (fingerprintBits)
open V19ProtectedMiss (indicesAt)
open V19RoutineProofMul
open V19RecordProofProgram (Devices Generates Allocation)
open V19FiniteGateSet (basis)
open V19FinishProof (checkedRead fullAnswer)
open V19ResponderProofLabel (code)
open V19HeavyFreshTrial (Opened)
open V19GaugeProof (sourceAccept Same)
open V19GaugeProof.Bank (Factors)
open V19AdaptiveProofTrialData (Tagged)
open V19HeavySourceEstimate (estimator)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {A : V19UniformSender.Program} {sign : Bool} {a : ℕ}
    {X : Type} {r n b L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f A sign a (n x) (b x))

abbrev sender (A : V19UniformSender.Program) (n : X → ℕ) := fun x => width A (n x)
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
    (V19ResponderProofLabel.read I f (n x) (b x) z.site z.seed)
    (checkedRead R.G (b x) R.c R.j R.pick R.tape z.site z.seed)
    (fullAnswer R.G (b x) R.c R.j R.pick R.tape R.target)

open Matrix
open V19SlotProofFinalWire (bank)
open V19HeavySourceEstimate.Native (sourceGuessEffect)
open V19HeavyInstalledEstimate (component)

structure Certified (B : Systems D L) : Prop where
  guess : ∀ y : Query L,
    (B.guess y).dilation.initᴴ * (B.guess y).dilation.accept * (B.guess y).dilation.init =
      sourceGuessEffect I f (D y.x).G.circuit (n y.x) (D y.x).normal
        (component I f (n y.x) (D y.x).copy) (D y.x).copy sign y.val.1 y.val.2
  trial : ∀ z : Slots D L, ∃ J,
    Factors (bank (D z.query.x).G) J
      (V19RecordProofNative.trial (D z.query.x).G (b z.query.x)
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
    V19ParentProof.limit A I f (n x) (D x).normal (D x).copy q.1 q.2 ≤ 2^(n x)

end
end OwfCommit.V19FinalProof
