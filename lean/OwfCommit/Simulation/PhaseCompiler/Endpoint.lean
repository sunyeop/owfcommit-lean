import OwfCommit.Simulation.PhaseCompiler.Assemble
import OwfCommit.Machines.StackPrograms.Compose
import OwfCommit.Simulation.MeasuredSimulator

/-! Derive the registered three-stage compiler uniformly from a forward emitter. -/
namespace OwfCommit.RewindCompilerEndpoint

open UniformWordMachine StackProgramCompose RewindCompilerAssemble
open ClassicalInteraction GuessCircuitCost HamiltonianProtocol VerifiedSimulation
open SZKApproximateRepeats VerifierSimulation RoundGenerator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The postprocessor's time bound is a function of the actual length of
its input. Its program and both clock coefficients are independent of W. -/
theorem postprocessor : ∃ B : Machine, ∀ {d} (W : PhysicalWorkspace.Program d),
    Outputs B (source W).length (source W) (GateStream.encode W.block) := by
  obtain ⟨P,h⟩ := uniform
  refine ⟨⟨P,5001,4⟩,?_⟩
  intro d W
  obtain ⟨a,r,o⟩ := h W
  refine ⟨a,P.run_more_fuel r ?_,o⟩
  change 5000*((source W).length+1)^4+1 ≤ 5001*((source W).length+1)^4
  have : 1 ≤ ((source W).length+1)^4 := Nat.one_le_pow _ _ (by omega)
  omega

theorem completed {C : Machine} {J : Round} {b : GateStream.Block}
    (out : Outputs C J.size (RoundInput.input J) (GateStream.encode b)) :
    ∃ o, execute C J = some o ∧ o.block = b := by
  obtain ⟨a,h,e⟩ := out
  refine ⟨⟨a,b,(GateStream.decodeMetered a.output).2⟩,?_,rfl⟩
  rw [execute,h]
  change (do
    let block ← (GateStream.decodeMetered a.output).1
    some (⟨a,block,(GateStream.decodeMetered a.output).2⟩ : Output)) = _
  rw [GateStream.decodeMetered_fst,e,GateStream.decode_encode]
  rfl

theorem compiler (M : Machine) (W : (J : Round) → PhysicalWorkspace.Program J.d)
    (raw : ∀ J : Round, Outputs M J.size (RoundInput.input J) (source (W J))) :
    ∃ C : Compiler, ∀ J, (C.result J).block = (W J).block := by
  obtain ⟨B,post⟩ := postprocessor
  obtain ⟨C,run⟩ := compose M B
  have result (J : Round) : ∃ o, execute C J = some o ∧ o.block = (W J).block :=
    completed (run (raw J) (post (W J)))
  let D : Compiler := ⟨C,fun J => by
    obtain ⟨o,r,_⟩ := result J
    simp [r]⟩
  refine ⟨D,?_⟩
  intro J
  obtain ⟨o,r,e⟩ := result J
  have same : D.result J = o := Option.some.inj ((D.ran J).symm.trans r)
  exact same.symm ▸ e

/-- Only the two widths and the forward circuit have to be generated.
The emitted phase words and their full execution cost are derived. -/
structure Forward (A : NativePrograms) where
  machine : A.Verifier → Machine
  program : A.Verifier → (J : Round) → PhysicalWorkspace.Program J.d
  raw : ∀ V (J : Round), Outputs (machine V) J.size (RoundInput.input J) (source (program V J))
  valid : ∀ V J, (program V J).Preserves

variable {A : NativePrograms}

def generated (D : Forward A) : MeasuredSimulator.Generated A where
  compiler V := (compiler (D.machine V) (D.program V) (D.raw V)).choose
  program := D.program
  emitted V := (compiler (D.machine V) (D.program V) (D.raw V)).choose_spec
  valid := D.valid

theorem physical (D : Forward A) (V : A.Verifier) (J : Round) :
    (((generated D).compiler V).result J).block = (D.program V J).block :=
  (generated D).emitted V J

theorem charged (D : Forward A) (V : A.Verifier) :
    ∃ c k : ℕ, ∀ J, charge J (((generated D).compiler V).result J) ≤ c*J.size^k :=
  ((generated D).compiler V).polynomial

end

end OwfCommit.RewindCompilerEndpoint
