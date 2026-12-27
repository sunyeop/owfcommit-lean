import OwfCommit.Circuits.Embedding.BasisModel
import OwfCommit.Circuits.GateLists.GatesUniform
import OwfCommit.Machines.GateStreams.Mask

/-!
# Computing all gate controls inside the fixed circuit

The reversible transducer reads the classical part of the initial
qubits and writes the bank of instruction masks. Both the circuit and
the tape width are independent of the image and random string.
-/
namespace OwfCommit.CircuitBasis

open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open UniformInverter (inputWord)
open GateStream (rawStep)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times power)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair)
open CircuitInverter (Inverter Sized sized_iff Input query extent)
open GateStreamCodeMask (tape)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (A : Inverter)

theorem sized_sites : Sized A.sites := by
  have Q := (sized_iff _).mp A.qubits_uniform
  have T := (sized_iff _).mp A.sweeps_uniform
  have F := publicFits
  exact (sized_iff _).mpr (times F T
    (times F (number F 10) (power F (plus F Q (number F 1)) 3)))

def masks (x : Input) :=
  tape (A.qubits x.1) (A.sites x.1) ((A.circuit x).word.map rawStep)

theorem generator : Computes extent query (masks A) := by
  have F : Fits extent query := self _
  have N := CircuitInverter.size_computed
  have Q := A.qubits_uniform.invoke F N
  have D : Computes extent query (digits fun x => (A.circuit x).depth) :=
    (A.sweeps_uniform.invoke F N).output fun x => congrArg ones (A.fixed x).symm
  have T := (sized_sites A).invoke F N
  exact GateStreamCodeMask.record F Q T
    (CircuitGates.commands_of_access (C := A.circuit) F Q D A.access.access)

def Writes (M : Machine) : Prop :=
  ∀ (x : Input) (m : ℕ) (b : Bits m), List.ofFn b = query x →
    Outputs M m (inputWord m b) (masks A x)

theorem controller : ∃ M, Writes A M := by
  have F : Fits extent (pair extent query) :=
    WordAlgorithmPair.bounded (self _) (self extent)
  have H := (WordAlgorithmPair.tail F).seq (generator A)
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine H (fits_of_computes H F)
  refine ⟨M,fun x m b eq => ?_⟩
  have l : m = extent x := by rw [extent,← eq,List.length_ofFn]
  rw [inputWord,eq]
  simp only [GateStream.unary,List.append_assoc,List.cons_append,List.nil_append,l]
  exact ok x

theorem word_le (x : Input) : (A.circuit x).word.length ≤ A.sites x.1 :=
  (A.circuit x).word_length_le.trans (A.site_bound x)

end
end OwfCommit.CircuitBasis
