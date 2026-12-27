import OwfCommit.Circuits.Wiring.Layout
import OwfCommit.Simulation.Randomness.InitShape
import OwfCommit.Simulation.PhaseCompiler.Assemble

/-! Concatenate the physical preparation and schedule. Both parts are
emitted in the same qubit order and preserve the same private subspace. -/
namespace OwfCommit.SimulationBranchLayoutCode

open CoherentSimulationShape (Setup physical workspace)
open UniformWordMachine (Machine)
open VerifierInputWalk (Steps)
open SimulatorCoinsInitShape (prepare)
open CircuitWiringLayout (body)
open PhysicalGateSupport (stepBlockCheck)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmList (concatenate)
open StackProgramCode (Word)
open VerifierInputField (unary)
open VerifierInputList (Commands code)
open GateArithmeticPacket (cat)
open GateStream (rawStep encodeWord)

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def forward (B : Setup) (M : Machine) : Steps (physical B M) :=
  prepare B M ++ body B M

theorem checked {d : ℕ} (B : Setup) (M : Machine) (dim : 2^B.p = d) :
    (forward B M).all (stepBlockCheck (d * 2^workspace B M)) = true := by
  rw [forward,List.all_append,SimulatorCoinsInitShape.blockCheck B M dim,
    CircuitWiringLayout.blockCheck_dim B M dim]
  rfl

def packet (B : Setup) (M : Machine) : Word :=
  RewindCompilerStream.inputWord B.p (workspace B M) (encodeWord ((forward B M).map rawStep))

variable {X : Type} {r : X → ℕ} {u : X → Word}
    (B : X → Setup) (M : Machine) (input : Fits r u)
    (P : Computes r u (digits fun x => (B x).p))
    (K : Computes r u (digits fun x => (B x).k))
    (T : Computes r u (digits fun x => (B x).t))
    (C : Computes r u (digits fun x => (B x).c))
    (H : Computes r u (fun x => (B x).header))

include input P K T C H

theorem commands :
    Commands r u (fun x => (forward (B x) M).map rawStep) := by
  have Q := CircuitWiringLayout.physical_digits B M input P K T C H
  have first := SimulatorCoinsInitShape.commands M (S := B) input Q P T H C
  have rest := CircuitWiringLayout.commands B M input P K T C H
  simp only [forward,List.map_append]
  exact concatenate input first rest

theorem emit : Computes r u (fun x => packet (B x) M) := by
  have W := CircuitWiringLayout.workspace_digits B M input P K T C H
  exact cat input (cat input (unary input P) (unary input W))
    (code input (commands B M input P K T C H))

end
end OwfCommit.SimulationBranchLayoutCode
