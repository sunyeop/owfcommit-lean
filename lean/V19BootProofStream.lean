import V19BootProofBlock
import V19WireProofCommands

/-! Uniform serialization of the rotated physical word, with the two
empty auxiliary streams required by the typed gate decoder. -/
namespace OwfCommit.V19BootProofStream

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit byTest casesOf defaultCase)
open V19HonestProofBits (len)
open V19BootProofScript (History Script readout)
open V19ScheduleProofPlan (bytes bytes_length)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions gatesOf)
open V19FiniteGateSet (basis)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open V19UniformSender (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false


open V19UniformWordMachine (Machine)
open V19CoherentProofShape (Setup physical workspace)
open V19BootProofRotate (wire addr)
open V19BootProofBlock (block)
open V19PathProofLayoutCode (forward)
open V19GateStream (rawStep)
open V19WireProofLayout (workspace_digits physical_digits)

variable {X : Type} {r q : X → ℕ} {u : X → Word}

theorem wiring (input : Fits r u) (Q : Computes r u (digits q)) :
    Given r u (fun i => q i + 2) (fun i j => ones (wire (q i) j).val) := by
  have L := plus input Q (number input 2)
  have D := room input L
  have N := V19CircuitProofTable.index input L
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
  have D := V19PathProofLayoutCode.commands B M input P K T C H
  exact V19WireProofCommands.commands
    (fun i => wire ((B i).p+workspace (B i) M)) (fun i => forward (B i) M)
    input Q Q (wiring input (plus input P E)) D

theorem encode :
    Computes r u (fun i => (block (B i) M).encode) := by
  have Q := V19DecodeProofField.unary input (physical_digits B M input P K T C H)
  have G := V19DecodeProofList.code input (circuit B M input P K T C H)
  have E := literal input [false]
  exact cat input (cat input (cat input Q G) E) E

end
end OwfCommit.V19BootProofStream
