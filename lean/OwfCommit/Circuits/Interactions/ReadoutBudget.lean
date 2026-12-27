import OwfCommit.Circuits.Interactions.ReadoutBase
import OwfCommit.Circuits.Simulation.Simulator

/-!
# Uniform cost of reading a field at the simulator output

The generator receives the unary number of private qubits. Its bound
covers the whole gate list. The measurement charge includes preparation,
all gates, reading the output wires and discarding the clean work qubits.
-/
namespace OwfCommit.CircuitReadout

open FrontierCircuit.Control (Static encode)
open CircuitOracle (Realizes)
open CanonicalCircuit (Evaluated)
open UniformTuringMachine (Runs)
open WordAlgorithmPair (pack)
open StackProgramUnary (ones)
open WordAlgorithmGrowth (Poly)
open CircuitSimulatorTrace (wires)
open Turing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

variable {d : ℕ → ℕ} (f : FunctionFamily d)

structure Meter where
  block : Static d
  implementation : Realizes f block
  generation : ℕ → ℕ
  bound : Poly id generation
  writer : ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ), Finite Λ ∧
    ∀ p, Runs M (ones p) (pack (d p) (pack (block.extra p) (encode (block.code p)))) (generation p)

theorem compile (h : Evaluated f) : Nonempty (Meter f) := by
  obtain ⟨B,v⟩ := CircuitOracle.compile f h
  obtain ⟨Λ,I,M,fin,c,k,r⟩ := B.writer
  exact ⟨B,v,fun p => c*(p+1)^k,⟨c,k,fun _ => le_rfl⟩,Λ,I,M,fin,r⟩

namespace Meter

variable {f} (T : Meter f)

def charge (p : ℕ) := T.generation p + T.block.size p + T.block.wires p

theorem cost : Poly id T.charge :=
  (T.bound.add T.block.polynomial).add
    (T.block.polynomial.mono fun _ => Nat.le_add_right _ _)

theorem count (p : ℕ) :
    T.generation p + T.block.extra p + d p + (T.block.atSize p).length +
      (d p + T.block.extra p) ≤ T.charge p := by
  unfold charge Static.size Static.wires
  omega

open private OwfCommit.SourceSimulator.sum_bound from OwfCommit.Simulation.SourceSimulator

theorem total {V S : Type} {B : V → S} {clock : S → ℕ → Message → ℕ → ℕ}
    (old : SourceSimulator.Polynomial B clock) :
    SourceSimulator.Polynomial B (fun A n x m => clock A n x m + T.charge (wires m)) := by
  intro A
  let I := ℕ × Message × ℕ
  let z := fun i : I => SourceSimulator.inputSize i.1 i.2.1 i.2.2
  obtain ⟨c,k,h⟩ := old A
  obtain ⟨a,b,s⟩ := T.cost
  have u := OwfCommit.SourceSimulator.sum_bound (z := z)
    (f := fun i => clock (B A) i.1 i.2.1 i.2.2)
    (g := fun i => T.charge (wires i.2.2))
    (fun _ => Nat.succ_pos _)
    ⟨c,k,fun _ => h _ _ _⟩
    ⟨a,b,fun i => (s _).trans (Nat.mul_le_mul_left a
      (Nat.pow_le_pow_left (show wires i.2.2 + 1 ≤ z i by
        unfold z wires SourceSimulator.inputSize
        omega) b))⟩
  obtain ⟨t,k',le⟩ := u
  exact ⟨t,k',fun n x m => le (n,x,m)⟩

end Meter
end
end OwfCommit.CircuitReadout
