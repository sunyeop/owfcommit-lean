import OwfCommit.Circuits.Printing.Uniform

/-!
# A circuit description with a self-delimiting capacity field

The printer emits the capacity followed by the gate description. The reader
can recover both fields from the output without executing the graph compiler
or reconstructing the verifier.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction
open UniformDirectedCompiler (Compiler)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmPair (pack)
open WordAlgorithmPredicate (iteWord)
open TranscriptCircuit (Simulator Recorder Subject capacity_computes allocationSize_eq)
open TranscriptBuffer (Processor)
open CircuitSimulatorTrace (wires)
open UniformTuringMachine (computes_iff)
open PrivateDimension (inactiveVerifier)
open CircuitFrames (unpack unpack_pack)
open StackProgramUnary (ones)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 2900

variable {R : Relation} (D : Compiler R) {H : Processor} (S : Simulator H) (A : Subject)

local notation "D₀" => D.toBinary.toReduction

def roomOf (b : Request) :=
  if 2^Nat.clog 2 b.d = b.d then Recorder.room D₀ (S.record A) b.n b.x b.d
  else Recorder.room D₀ (S.record inactiveVerifier) b.n b.x 1

theorem room_code {X : Type} {r n p : X → ℕ} {u v : X → Message}
    (F : Fits r u) (N : Computes r u (digits n)) (V : Computes r u v)
    (P : Computes r u (digits p)) :
    Computes r u (digits fun i => Recorder.room D₀ (S.record A) (n i) (v i) (2^p i)) := by
  have G := (graphTable D F N V).1
  have L := HonestImplementationBits.len F V
  have space := plus F P (plus F (times F (number F 2) L) (number F 1))
  have size := plus F (plus F (plus F N G) space) (number F 1)
  apply (capacity_computes (S.record A).coefficient (S.record A).degree F size).output
  intro i
  exact congrArg (fun k => ones (TranscriptCircuit.capacity (S.record A).coefficient
    (S.record A).degree k)) (allocationSize_eq D₀ (n i) (v i) (p i))

theorem room_generated : Request.Generates (digits (roomOf D S A)) := by
  obtain ⟨V,P,C⟩ := Request.decoded
  have active := room_code D S A Request.room Request.parameter V P
  have idle := room_code D S inactiveVerifier Request.room Request.parameter V (number Request.room 0)
  apply (iteWord Request.room C active idle).output
  intro b
  by_cases h : 2^Nat.clog 2 b.d = b.d
  · simp only [digits,roomOf,h,ite_true]
  · simp only [digits,roomOf,h,ite_false,pow_zero]

def description (b : Request) := pack (roomOf D S A b) (output D S A b)

theorem description_code : Request.Generates (description D S A) :=
  WordAlgorithmPair.mk Request.room (room_generated D S A) (generated D S A)

/--
One writer handles every simulator request. Unpacking its output recovers
the requested capacity and the circuit description exactly.
-/
theorem describe : ∃ W : Writer, ∀ b : Request,
    unpack (W.output b.input) = (roomOf D S A b, output D S A b) := by
  obtain ⟨w,h,e⟩ := CircuitSimulatorMask.total (description_code D S A)
  refine ⟨⟨w,(computes_iff w).mpr h⟩,fun b => ?_⟩
  change unpack (w b.input) = _
  rw [e,description,unpack_pack]

end
end OwfCommit.PrintedCircuit
