import OwfCommit.Circuits.Frontier.HonestDevice

/-!
# Charging a fresh circuit description at every invocation

A single finite TM0 for each static family writes its complete Cslib
description from the unary packet length. Count its running time, the
wires and gates, and one final read per physical wire. The joint bound
also includes the original NAND circuit and the classical TM0 evaluator.
-/

namespace OwfCommit.FrontierCircuit.Honest

open Turing
open CircuitBoolean (Family)
open UniformTuringMachine (Runs)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmPair (pack)
open StackProgramUnary (ones)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

namespace Device

variable {A : Family} (U : Device A)

def layout (l : ℕ) := pack (CircuitClassical.data U.capacity l)
  (pack (U.block.extra l) (Control.encode (U.block.code l)))

structure Writer where
  states : Type
  start : Inhabited states
  finite : Finite states
  table : TM0.Machine (Option Bool) states
  coefficient : ℕ
  degree : ℕ
  generated : ∀ l, @Runs states start table (ones l) (U.layout l) (coefficient*(l+1)^degree)

def writer : U.Writer := Classical.choice (by
  obtain ⟨Λ,I,M,F,c,k,h⟩ := U.block.writer
  exact ⟨⟨Λ,I,F,M,c,k,h⟩⟩)

def generation (l : ℕ) := U.writer.coefficient*(l+1)^U.writer.degree

theorem table (l : ℕ) :
    @Runs U.writer.states U.writer.start U.writer.table (ones l) (U.layout l) (U.generation l) :=
  U.writer.generated l

theorem generation_poly : Poly id U.generation :=
  ⟨U.writer.coefficient,U.writer.degree,fun _ => le_rfl⟩

def price (M : Engine A) (l : ℕ) := A.wireCount l + M.clock l + U.generation l +
  U.block.size l + U.block.wires l

theorem price_poly (M : Engine A) : Poly id (U.price M) :=
  ((((A.polynomial.add M.clock_poly).add U.generation_poly).add U.polynomial).add
    (U.polynomial.mono fun _ => Nat.le_add_right _ _))

end Device

variable {P : BitProtocol} {X : Type} {r : X → ℕ} {u v : X → Message}

def Program.price (U : Program r u v) := U.device.price U.machine

theorem Program.price_poly (U : Program r u v) : Poly id U.price :=
  U.device.price_poly U.machine

theorem Program.charged (U : Program r u v) :
    Poly r (fun x => U.price (u x).length) :=
  U.price_poly.compose (a := fun x => (u x).length) U.fits

def Hardware.price (U : Hardware P) : Work := fun k => (U.device k).price (U.machine k)

theorem Hardware.charged (U : Hardware P) : Bounded P U.price :=
  bounded_of_calls U.bound U.price (fun k => (U.device k).price_poly (U.machine k))

end
end OwfCommit.FrontierCircuit.Honest
