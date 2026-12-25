import V19CoherentProofMachine
import V19PathProofLayout
import V19PathProofNative
import V19RejectProofLink

/-! The fixed emitter and its exact measured action, for every adaptive verifier and reference register. -/
namespace OwfCommit.V19CoherentProofCore

open V19StackProofCode (Word)
open V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin V19RoutineProofMul
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofPair (pack pair pack_len)
open V19RoutineProofScan (project prefixLen wrap)
open V19RoutineProofPredicate (natLt iteWord)
open V19CircuitProofPacket (cat)
open V19AdaptiveVerifierProgram (Program)
open V19UniformWordMachine (Machine)
open V19DecodeProofLoad (gatesOf)
open V19ScheduleProofPlan (bytes bytes_length)
open V19ScheduleProofControl (slot steps)
open V19ScheduleProofSchedule (schedule)
open V19CoherentProofShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open V19CoherentProofStage (Bounded ComputesPlan)
open GuessCircuitCost (Round)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19RoundProofInput (roomFor)
open V19DrawProofBits (width)
open scoped Classical
open V19CoherentProofInput (setup headerCode bounded)
open V19CoherentProofMachine (uniform)
open V19RejectProofCode (Ready Core)
open V19RejectProofColumns (Accurate Correct actual)
open V19RejectProofLink (Source generated)
open V19RejectProofSession (Supported)
open V19PathProofSpec (Realization)
open ClassicalInteraction KrausEquality
open VerifiedSimulation RewindCircuit
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)

local notation "P" => V19PublicTheorem.protocol I.wire f

def assemble (f : FunctionFamily d) (C : Code I) (W : WidthCode d)
    (A : Program) (M : Machine) : Core A where
  output x := V19PathProofLayout.W (setup A (V19PublicTheorem.protocol I.wire f) x.val) M rfl
  valid x := V19PathProofLayout.valid (setup A (V19PublicTheorem.protocol I.wire f) x.val) M rfl x.property.1
  raw := by
    have all := V19PathProofLayout.source (d := Round.d) (setup A (V19PublicTheorem.protocol I.wire f)) M (fun _ => rfl) roomFor
      V19RoundProofInput.qubits (V19ScheduleProofEndpoint.slotWidth A)
      (V19ScheduleProofEndpoint.count f C W) (V19DrawProofRound.fairWidth f C W) headerCode
    exact all.restrict (fun x : Ready A => x.val)

def source (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) : Source :=
  fun A => assemble f C W A (uniform hf C W A).choose

def realization (x : Ready A) :
    Realization ((source hf C W A).output x) (schedule A P x.val) (steps P x.val) :=
  V19PathProofLayout.realization (setup A (V19PublicTheorem.protocol I.wire f) x.val) (uniform hf C W A).choose rfl
    x.property.1 (schedule A P x.val) (bounded A P x.val) ((uniform hf C W A).choose_spec x.val)

theorem correct : Correct P (source hf C W A) :=
  V19PathProofNative.correct A P (source hf C W A) (realization hf C W A)

theorem measured : V19MeasuredBranchSimulator.Measured P (generated I f (source hf C W)) :=
  V19RejectProofLink.measured I f _ (correct hf C W)

open V19RejectProofCode (program valid)
open V19VerifierScopeWitness (physical preserves)

theorem agreement (J : Round) (σ : Operator J.d) :
    privateAction ((actual A P J).kraus true) σ =
      privateAction (matchedKraus ((program (source hf C W A) J).circuit
        (valid (source hf C W A) J))) σ := by
  suffices h : ∀ (D : V19PhysicalWorkspace.Program J.d) (good : D.Preserves),
      D = program (source hf C W A) J →
      privateAction ((actual A P J).kraus true) σ = privateAction (matchedKraus (D.circuit good)) σ from
    h _ _ rfl
  intro D good eq
  by_cases supported : Supported A J
  · have e : D = (source hf C W A).output ⟨J,supported⟩ := eq.trans (dite_eq_left supported)
    clear eq
    subst D
    exact V19PathProof.agreement _ good (realization hf C W A ⟨J,supported⟩)
      (V19ScheduleProofSchedule.matched A P J) σ
  · have e : D = physical J.d := eq.trans (dite_eq_right supported)
    clear eq
    subst D
    exact V19RejectProofPhysical.agreement A P J supported σ

/-- Exact equality holds on arbitrary joint inputs, including rejected dimensions. -/
theorem exactBranch (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    ((program (source hf C W A) J).circuit (valid (source hf C W A) J)).matchedOutput
      (jointToOperator ρ) = jointToOperator ((actual A P J).branch true ρ) :=
  matchedOutput_eq_branch_of_matrixUnits _ _ (fun _ _ => (agreement hf C W A J _).symm) ρ

end

end OwfCommit.V19CoherentProofCore
