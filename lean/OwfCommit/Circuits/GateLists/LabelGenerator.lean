import OwfCommit.Circuits.GateLists.LabelHeader
import OwfCommit.Circuits.GateLists.LabelClean

/-!
# Unary security clock for reversible labels

Recover the true number of index wires from the boot packet, including
its zero-width fallback. The generator emits both circuit descriptions
and the split between public input and coherent index from unary n alone.
-/
namespace OwfCommit.CircuitLabel

open FrontierCircuit (Device alphabet)
open FrontierCircuit.Control (Static encode)
open UniformTuringMachine (Polynomial unary_iff)
open CircuitSelector (Source Job initial_eq)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmJoin (digits number plus)
open WordAlgorithmPair (pack mk)
open WordAlgorithmPredicate (iteWord)
open CircuitBasis (publicFits)
open CircuitTMReverse (Uniform)
open StackProgramUnary (ones)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000
set_option maxRecDepth 2300

variable (A : Device)

theorem memory_computes : Computes id (digits id) (digits (memoryBits A)) := by
  obtain ⟨B,rfl⟩ := A.represented
  have F := (Source.network_uniform B).start
  have m := iteWord publicFits (F.good publicFits) F.memory (number publicFits 0)
  apply m.output
  intro n
  simp only [digits,memoryBits,Device.realize]
  unfold CircuitModel.Network.denote
  dsimp only
  rw [← initial_eq,Job.prepare_bits]
  change (if ((Source.network B).start n).Good then
      ones ((Source.network B).start n).memory else ones 0) =
    ones ((Source.network B).start n).bits
  unfold Job.bits
  split <;> rfl

theorem offset_computes : Computes id (digits id) (digits (offset A)) := by
  have N := identity id (digits id)
  have two := number publicFits 2
  have bound := limit_computes A publicFits N
  exact plus publicFits (plus publicFits N (WordAlgorithmMul.times publicFits two bound)) two

theorem extent_computes : Computes id (digits id) (digits (extent A)) :=
  plus publicFits (offset_computes A) (memory_computes A)

def description {q : ℕ → ℕ} (B : Static q) (n : ℕ) :=
  pack (q n) (pack (B.extra n) (encode (B.code n)))

theorem description_computes {q : ℕ → ℕ} (B : Static q) :
    Computes id (digits id) (fun n => description B (extent A n)) := by
  have U : Uniform (description B) := (unary_iff _).mp B.writer
  exact (extent_computes A).seq ((U.computes.restrict (extent A)).raise (extent_poly A))

namespace Implementation
variable {A} (L : Implementation A)

def layout (n : ℕ) : Message :=
  pack (offset A n) (pack (memoryBits A n)
    (GraphWire.frame (description L.array (extent A n)) ++
      description (undo L.array) (extent A n)))

theorem generated : Polynomial id ones L.layout := by
  apply (unary_iff _).mpr
  apply Uniform.of_computes
  have F := description_computes A L.array
  have R := description_computes A (undo L.array)
  exact WordAlgorithmPair.mk publicFits (offset_computes A)
    (WordAlgorithmPair.mk publicFits (memory_computes A)
    (GateArithmeticPacket.cat publicFits (WordAlgorithmScan.wrap publicFits F) R))

theorem gates (n p : ℕ) :
    Circuit.IsOver alphabet (L.forward n p) ∧ Circuit.IsOver alphabet (L.reverse n p) :=
  ⟨L.array.over _,inverse_over L.array _⟩

end Implementation
end
end OwfCommit.CircuitLabel
