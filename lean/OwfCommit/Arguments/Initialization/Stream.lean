import OwfCommit.Arguments.Initialization.Block
import OwfCommit.Circuits.Wiring.Commands

/-! Uniform serialization of the rotated physical word, with the two
empty auxiliary streams required by the typed gate decoder. -/
namespace OwfCommit.ProverInitializationStream

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false


open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup physical workspace)
open ProverInitializationRotate (wire addr)
open ProverInitializationBlock (block)
open SimulationBranchLayoutCode (forward)
open GateStream (rawStep)
open CircuitWiringLayout (workspace_digits physical_digits)

variable {X : Type} {r q : X → ℕ} {u : X → Word}

theorem wiring (input : Fits r u) (Q : Computes r u (digits q)) :
    Given r u (fun i => q i + 2) (fun i j => ones (wire (q i) j).val) := by
  have L := plus input Q (number input 2)
  have D := room input L
  have N := GateArithmeticTable.index input L
  have E := lift input L Q
  have T := number D 2
  apply (iteWord D (natLt D N T) (plus D E N) (minus D N T)).output
  intro i
  simp only [digits,wire,addr,Function.Embedding.coeFn_mk]
  split <;> rfl

variable (B : X → Setup) (M : Machine) (input : Fits r u)
    (P : Computes r u (digits fun x => (B x).p))
    (K : Computes r u (digits fun x => (B x).k))
    (T : Computes r u (digits fun x => (B x).t))
    (C : Computes r u (digits fun x => (B x).c))
    (H : Computes r u (fun x => (B x).header))

include input P K T C H

theorem env : Computes r u (digits fun i => (block (B i) M).env) :=
  plus input (workspace_digits B M input P K T C H) (number input 2)

theorem circuit :
    Commands r u (fun i => (block (B i) M).steps.map rawStep) := by
  have E := workspace_digits B M input P K T C H
  have Q := physical_digits B M input P K T C H
  have D := SimulationBranchLayoutCode.commands B M input P K T C H
  exact CircuitWiringCommands.commands
    (fun i => wire ((B i).p+workspace (B i) M)) (fun i => forward (B i) M)
    input Q Q (wiring input (plus input P E)) D

theorem encode :
    Computes r u (fun i => (block (B i) M).encode) := by
  have Q := VerifierInputField.unary input (physical_digits B M input P K T C H)
  have G := VerifierInputList.code input (circuit B M input P K T C H)
  have E := literal input [false]
  exact cat input (cat input (cat input Q G) E) E

end
end OwfCommit.ProverInitializationStream
