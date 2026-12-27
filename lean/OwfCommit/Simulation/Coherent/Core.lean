import OwfCommit.Simulation.Coherent.Machine
import OwfCommit.Simulation.BranchWeights.Layout
import OwfCommit.Simulation.BranchWeights.Native
import OwfCommit.Simulation.RejectedRounds.Link

/-! The fixed emitter and its exact measured action, for every adaptive verifier and reference register. -/
namespace OwfCommit.CoherentSimulationCore

open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (project prefixLen wrap)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)
open AdaptiveVerifierProgram (Program)
open UniformWordMachine (Machine)
open VerifierInputLoad (gatesOf)
open RoundSchedulePlan (bytes bytes_length)
open RoundScheduleControl (slot steps)
open RoundSchedule (schedule)
open CoherentSimulationShape (Setup bank reads outputs input input_length clock clock_length zeroes)
open CoherentSimulationStage (Bounded ComputesPlan)
open GuessCircuitCost (Round)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open RoundInputCodeInput (roomFor)
open SimulatorCoinsBits (width)
open scoped Classical
open CoherentSimulationInput (setup headerCode bounded)
open CoherentSimulationMachine (uniform)
open RejectedRoundCode (Ready Core)
open RejectedRoundColumns (Accurate Correct actual)
open RejectedRoundLink (Source generated)
open RejectedRoundSession (Supported)
open SimulationBranchSpec (Realization)
open ClassicalInteraction KrausEquality
open VerifiedSimulation RewindCircuit
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)

local notation "P" => PublicTheorem.protocol I.wire f

def assemble (f : FunctionFamily d) (C : Code I) (W : WidthCode d)
    (A : Program) (M : Machine) : Core A where
  output x := SimulationBranchLayout.W (setup A (PublicTheorem.protocol I.wire f) x.val) M rfl
  valid x := SimulationBranchLayout.valid (setup A (PublicTheorem.protocol I.wire f) x.val) M rfl x.property.1
  raw := by
    have all := SimulationBranchLayout.source (d := Round.d) (setup A (PublicTheorem.protocol I.wire f)) M (fun _ => rfl) roomFor
      RoundInputCodeInput.qubits (RoundScheduleEndpoint.slotWidth A)
      (RoundScheduleEndpoint.count f C W) (SimulatorCoinsRound.fairWidth f C W) headerCode
    exact all.restrict (fun x : Ready A => x.val)

def source (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) : Source :=
  fun A => assemble f C W A (uniform hf C W A).choose

def realization (x : Ready A) :
    Realization ((source hf C W A).output x) (schedule A P x.val) (steps P x.val) :=
  SimulationBranchLayout.realization (setup A (PublicTheorem.protocol I.wire f) x.val) (uniform hf C W A).choose rfl
    x.property.1 (schedule A P x.val) (bounded A P x.val) ((uniform hf C W A).choose_spec x.val)

theorem correct : Correct P (source hf C W A) :=
  SimulationBranchNative.correct A P (source hf C W A) (realization hf C W A)

theorem measured : MeasuredBranchSimulator.Measured P (generated I f (source hf C W)) :=
  RejectedRoundLink.measured I f _ (correct hf C W)

open RejectedRoundCode (program valid)
open VerifierScopeWitness (physical preserves)

theorem agreement (J : Round) (σ : Operator J.d) :
    privateAction ((actual A P J).kraus true) σ =
      privateAction (matchedKraus ((program (source hf C W A) J).circuit
        (valid (source hf C W A) J))) σ := by
  suffices h : ∀ (D : PhysicalWorkspace.Program J.d) (good : D.Preserves),
      D = program (source hf C W A) J →
      privateAction ((actual A P J).kraus true) σ = privateAction (matchedKraus (D.circuit good)) σ from
    h _ _ rfl
  intro D good eq
  by_cases supported : Supported A J
  · have e : D = (source hf C W A).output ⟨J,supported⟩ := eq.trans (dite_eq_left supported)
    clear eq
    subst D
    exact SimulationBranch.agreement _ good (realization hf C W A ⟨J,supported⟩)
      (RoundSchedule.matched A P J) σ
  · have e : D = physical J.d := eq.trans (dite_eq_right supported)
    clear eq
    subst D
    exact RejectedRoundPhysical.agreement A P J supported σ

/-- Exact equality holds on arbitrary joint inputs, including rejected dimensions. -/
theorem exactBranch (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    ((program (source hf C W A) J).circuit (valid (source hf C W A) J)).matchedOutput
      (jointToOperator ρ) = jointToOperator ((actual A P J).branch true ρ) :=
  matchedOutput_eq_branch_of_matrixUnits _ _ (fun _ _ => (agreement hf C W A J _).symm) ρ

end

end OwfCommit.CoherentSimulationCore
