import OwfCommit.Arguments.OpeningDevices.Source
import OwfCommit.Arguments.OpeningDevices.Numbers
import OwfCommit.Recording.ParentCircuit.Family

/-! A guarded physical trial for every short query at the registered
parameters. -/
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
  PublicModelSchedule.trials RepairOperation.ipull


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


open LengthNormalization (Secure)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open RecorderControllerPhysical (bits)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {X : Type}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    (n : X → ℕ) {r L : X → ℕ} {u : X → Word}
    (D : ∀ x, Task I f a.sender a.orientation a.bindingExponent (n x) (bits d q a n x))
    (hf : Secure f) (C : Code I) (W : WidthCode d)
    (H : Public D r u L) (tiny : Tiny D L)

include C W H in
theorem parameters_count : Counts D r u :=
  registeredSizes I f q a (n := n) (h := fun x => (D x).normal) (sign := a.orientation)
    (fun x => (D x).G) C W H.fit H.size

include hf C W H tiny in
theorem registered : Nonempty (Factory D r u L) := by
  have S := parameters_count I f q a n D C W H
  refine build D H S hf C W ?_
  intro v w P O
  let x := fun z : Slots D L => z.query.x
  let val := fun z : Slots D L => z.query.val
  have A := P.base.trans O.base
  have V := O.base.get P.input
  obtain ⟨T,U⟩ := HonestSuffixCode.fields (q := val) A.fit V
  exact ParentCircuitFamily.build (i := fun z => (D (x z)).copy)
    (t := fun z => (val z).1) (c := fun z => (val z).2)
    (w := fun z => capacity n (bits d q a n) (x z)) I f q a (fun z => n (x z))
    (fun z => (D (x z)).normal) hf C W A.fit (A.get H.scale) (A.get H.size)
    (A.get H.copy) T U (fun z => tiny (x z) (val z) z.query.bound)
    (fields D) (A.get (cells D H S)) (off D H P O) (visible D H P O hf C W)

end
end OwfCommit.OpeningDevice
