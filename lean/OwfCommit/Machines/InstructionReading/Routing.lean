import OwfCommit.Circuits.OutputMap.Frame
import OwfCommit.Circuits.Wiring.Commands
import OwfCommit.Simulation.VerifierInput.Block
import OwfCommit.Circuits.Arithmetic.Native

/-! Uniformly place a variable-width physical circuit after a classical
header and run the reversible output reader with its result wires first. -/
namespace OwfCommit.InstructionReaderRouting

open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmSub
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmTable (Given)
open WordAlgorithmSum (testLt numEq)
open GateArithmeticTable (room lift index)
open WordAlgorithmList (concatenate)
open VerifierInputList (Commands)
open VerifierInputBlock (Fields typed)
open UniformWordMachine (Machine)
open UniformInverter (PhysicalStep)
open ReversibleOWF (compileAtWidth)
open GateStream (rawStep decode_encode)
open SamplerOutputFrame (size work source rotate processor)
open CircuitWiring (rename)

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r h q o m w : X → ℕ} {u : X → Word}

theorem placement (input : Fits r u) (H : Computes r u (digits h))
    (Q : Computes r u (digits q)) (O : Computes r u (digits o)) :
    Given r u q (fun x i => ones ((source (h x) (q x) (w x) (o x)) i).val) := by
  have A := room input Q
  exact plus A (lift input Q (plus input O (number input 1)))
    (plus A (lift input Q H) (index input Q))

theorem rotation (input : Fits r u)
    (N : Computes r u (digits fun x => size (m x) (w x) (o x)))
    (O : Computes r u (digits o)) :
    Given r u (fun x => size (m x) (w x) (o x))
      (fun x i => ones ((rotate (m x) (w x) (o x)) i).val) := by
  have K := plus input O (number input 1)
  have B : Computes r u (digits fun x => m x + w x) :=
    numEq (minus input N K) (fun x => by unfold size; omega)
  have A := room input N
  have I := index input N
  have T := lift input N B
  exact testLt A I T (plus A (lift input N K) I) (minus A I T)

theorem process (M : Machine) (input : Fits r u)
    (L : Computes r u (digits m)) (O : Computes r u (digits o)) :
    Computes r u (digits fun x => size (m x) (work M (m x)) (o x)) ∧
    Commands r u (fun x => (processor M (m x) (o x)).map rawStep) := by
  have F : Fields r u (fun x =>
      ⟨size (m x) (work M (m x)) (o x), compileAtWidth M (m x) (o x), [], []⟩) :=
    typed input (GateArithmeticNative.generate input L O M) (fun _ => decode_encode _)
  have N : Computes r u (digits fun x => size (m x) (work M (m x)) (o x)) := F.qubits
  exact ⟨N,CircuitWiringCommands.commands
    (fun x => rotate (m x) (work M (m x)) (o x)) (fun x => compileAtWidth M (m x) (o x))
    input N N (rotation input N O) F.forward⟩

theorem commands (M : Machine) (input : Fits r u) (H : Computes r u (digits h))
    (Q : Computes r u (digits q)) (O : Computes r u (digits o))
    (W : ∀ x, List (PhysicalStep (q x)))
    (C : Commands r u (fun i => (W i).map rawStep)) :
    Computes r u (digits fun i => size (h i+q i) (work M (h i+q i)) (o i)) ∧
    Commands r u (fun i =>
      (rename (source (h i) (q i) (work M (h i+q i)) (o i)) (W i) ++
        processor M (h i+q i) (o i)).map rawStep) := by
  obtain ⟨N,P⟩ := process M input (plus input H Q) O
  have R := CircuitWiringCommands.commands
    (fun i => source (h i) (q i) (work M (h i+q i)) (o i)) W
    input Q N (placement input H Q O) C
  refine ⟨N,?_⟩
  simp only [List.map_append]
  exact concatenate input R P

end OwfCommit.InstructionReaderRouting
