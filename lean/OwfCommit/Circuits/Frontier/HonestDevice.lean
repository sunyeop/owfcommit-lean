import OwfCommit.Circuits.Frontier.HonestOnline
import OwfCommit.Circuits.GateLists.Classical

/-!
# Static Cslib realizations of the same total NAND evaluators

The circuit description is written from the unary packet length by a
single external TM0. We use Cslib measurement and a fixed decoding of
the resulting bits. All equalities below include the public outputs,
rather than just the final accepting event.
-/

namespace OwfCommit.FrontierCircuit.Honest

open CircuitBoolean (Family)
open CircuitHonest (evaluate)
open CircuitClassical (Correct data law)
open WordAlgorithmGrowth (Poly)
open FiniteGateSet (basis)
open Cslib.Quantum (Circuit)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 580000

variable {A : Family} {X : Type} {r : X → ℕ} {u v : X → Message}
    {P : BitProtocol}

/-- The output width and number of scratch wires are generated
uniformly by the static circuit description. -/
structure Device (A : Family) where
  capacity : ℕ → ℕ
  block : Control.Static (data capacity)
  exact : Correct (evaluate A) capacity block

namespace Device

theorem of_engine (M : Engine A) : Nonempty (Device A) := by
  obtain ⟨c,B,H⟩ := CircuitClassical.compile _ M.uniform
  exact ⟨⟨c,B,H⟩⟩

variable (B : Device A)

def measure (w : Message) : PMF Message := law B.block w.length w.get

/-- This is equality on every word, including malformed packets. -/
theorem measure_eq (w : Message) : B.measure w = PMF.pure (evaluate A w) := by
  rw [measure,B.exact.law_eq,List.ofFn_get]

theorem gates (n : ℕ) : Circuit.IsOver alphabet (B.block.atSize n) := B.exact.gates n

theorem polynomial : Poly id B.block.size := B.exact.polynomial

end Device

structure Program {X : Type} (r : X → ℕ) (u v : X → Message) extends Execution r u v where
  device : Device nand

namespace Program

theorem compile (E : Execution r u v) : Nonempty (Program r u v) := by
  obtain ⟨B⟩ := Device.of_engine E.machine
  exact ⟨⟨E,B⟩⟩

def of_execution (h : Nonempty (Execution r u v)) : Program r u v :=
  Classical.choice (compile (Classical.choice h))

variable (U : Program r u v)

def measure (x : X) := U.device.measure (u x)

theorem correct_law (x : X) : U.measure x = PMF.pure (v x) := by
  rw [measure,U.device.measure_eq,U.correct]

theorem circuit_size : Poly r (fun x => U.device.block.size (u x).length) :=
  U.device.polynomial.compose (a := fun x => (u x).length) U.fits

theorem total_cost : Poly r (fun x => U.nand.wireCount (u x).length +
    U.machine.clock (u x).length + U.device.block.size (u x).length) :=
  (U.toExecution.wires.add U.toExecution.time).add U.circuit_size

/-- The law for any distribution on typed inputs, retaining an arbitrary
classical label of the same input through measurement. -/
theorem retained {Y : Type} (p : PMF X) (keep : X → Y) :
    (p.bind fun x => (U.measure x).map fun y => (keep x,y)) =
      p.map fun x => (keep x,v x) := by
  simp only [U.correct_law,PMF.pure_map]
  rfl

end Program

/-- Four circuits with the original online interfaces. -/
structure Hardware (P : BitProtocol) extends Online P where
  device : ∀ r, Device (select nand r)

namespace Hardware

theorem of_honest (h : CircuitHonest.Honest P) : Nonempty (Hardware P) := by
  obtain ⟨A⟩ := Online.of_honest h
  exact ⟨⟨A,fun r => Classical.choice (Device.of_engine (A.machine r))⟩⟩

variable (U : Hardware P)

def measure (q : Query P) : PMF Message := (U.device q.role).measure q.input

theorem correct_law (q : Query P) : U.measure q = PMF.pure q.output := by
  rw [measure,Device.measure_eq,q.correct U.valid]

def cost : Work := fun k => (U.device k).block.size

theorem bound_sum : Bounded P U.cost :=
  bounded_of_calls U.bound U.cost (fun k => (U.device k).polynomial)

/-- One bound for the sum of both external costs, even when the same
machine and circuit tables are reused on every position of a string. -/
theorem joint_cost :
    Bounded P (fun k n => (U.machine k).clock n + (U.device k).block.size n) :=
  bounded_of_calls U.bound _ (fun k => (U.machine k).clock_poly.add (U.device k).polynomial)

end Hardware

end
end OwfCommit.FrontierCircuit.Honest
