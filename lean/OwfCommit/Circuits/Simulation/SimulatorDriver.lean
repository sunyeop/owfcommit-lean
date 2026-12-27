import OwfCommit.Circuits.Simulation.SimulatorAccess
import OwfCommit.Circuits.GateLists.BooleanLayout

/-!
# Length-generated classical controllers and circuit size

Two fixed transducers generate complete NAND layouts from unary lengths.
The first circuit reports the physical width and the number of sweeps.
The second returns the bit for a specified time and local operation.
The bound below even pays for regenerating its NAND layout separately
for every location, including all the disabled locations.
-/
namespace OwfCommit.CircuitSimulatorDriver

open UniformWordMachine (Machine)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits)
open WordAlgorithmPair (pack)
open CircuitBoolean (Layout Uniform)
open CircuitGates (Circuit Location wiring)
open CircuitSimulatorMask (request request_length UniformAccess extension)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

structure Decoder where
  layout : ∀ n, Layout n
  generator : Machine
  emits : ∀ n, Outputs generator n (ones n) (layout n).encode

namespace Decoder

variable (D : Decoder)

def run (w : Message) := CircuitNP.decode ((D.layout w.length).run w)

theorem of_uniform {f : Message → Message} (H : Uniform f) :
    ∃ D : Decoder, D.run = f := by
  obtain ⟨L,M,emit,ok⟩ := H.direct
  exact ⟨⟨L,M,emit⟩,funext ok⟩

theorem wires_le (n : ℕ) : (D.layout n).wireCount ≤ D.generator.fuel n := by
  obtain ⟨out,ran,bytes⟩ := D.emits n
  have bounds := D.generator.run_bounds ran
  exact (D.layout n).size_le.trans (bytes ▸ bounds.1.trans bounds.2)

/-- Reading the input, generating the layout, evaluating all wires and
scanning the output once. There is a separate net per output bit. -/
def cost (n : ℕ) := n + D.generator.fuel n + (D.layout n).wireCount + ((D.layout n).capacity+1)

def budget (n : ℕ) := n + 3*D.generator.fuel n

theorem cost_le {m n : ℕ} (h : m ≤ n) : D.cost m ≤ D.budget n := by
  have count : (D.layout m).capacity+1 ≤ (D.layout m).wireCount := by
    have s : (D.layout m).capacity+1 = ∑ _ : Fin ((D.layout m).capacity+1), (1 : ℕ) := by simp
    exact s.le.trans (Finset.sum_le_sum fun _ _ => Nat.succ_pos _)
  have wires := D.wires_le m
  have fuel : D.generator.fuel m ≤ D.generator.fuel n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
  unfold cost budget
  omega

theorem budget_poly {X : Type} {r n : X → ℕ} (p : Poly r n) :
    Poly r (fun x => D.budget (n x)) :=
  p.add ((const r 3).mul (p.fuel D.generator))

end Decoder

structure Driver where
  shape : Decoder
  enable : Decoder

variable {X : Type} {u : X → Message} {r q : X → ℕ} {C : ∀ x, Circuit (q x)}

structure Describes (D : Driver) (u : X → Message) (C : ∀ x, Circuit (q x)) : Prop where
  shape : ∀ x, D.shape.run (u x) = pack (q x) (ones (C x).depth)
  enable : ∀ x (i : Fin (C x).depth) (a : Location (q x)),
    D.enable.run (request (u x) i.val a.1 a.2) = [(C x).enabled i a.1 a.2]

theorem generate (Q : Computes (fun x => (u x).length) u (digits q))
    (T : Computes (fun x => (u x).length) u (digits fun x => (C x).depth))
    (H : UniformAccess u C) :
    ∃ D : Driver, Describes D u C := by
  have input : Fits (fun x => (u x).length) u := self _
  obtain ⟨f,F,hf⟩ := extension (WordAlgorithmPair.mk input Q T)
  obtain ⟨g,G,hg⟩ := H
  obtain ⟨a,rfl⟩ := Decoder.of_uniform F
  obtain ⟨b,rfl⟩ := Decoder.of_uniform G
  exact ⟨⟨a,b⟩,hf,fun x i l => hg x i l.1 l.2⟩

namespace Driver

variable (D : Driver)

def sweepCost {p : ℕ} (w : Message) (i : ℕ) :=
  ((wiring p).map fun a => D.enable.cost (request w i a.1 a.2).length).sum

/-- Charge all the layout generators and wires. Include physical
allocation and release, all serial gate locations, and visits to the
rectangular array of possible addresses used to enumerate the wiring. -/
def charge {p : ℕ} (w : Message) (B : Circuit p) :=
  D.shape.cost w.length + 2*p + B.size + B.depth * (10*p^3) +
    ∑ i : Fin B.depth, D.sweepCost (p := p) w i.val

private theorem list_bound {α : Type} (f : α → ℕ) (z : ℕ) (h : ∀ a, f a ≤ z)
    (l : List α) : (l.map f).sum ≤ l.length*z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

theorem sweep_bound {p t : ℕ} (w : Message) (i : Fin t) :
    D.sweepCost (p := p) w i.val ≤
      (wiring p).length * D.enable.budget (t + 2*w.length + 3*p + 6) := by
  apply list_bound
  intro a
  exact D.enable.cost_le ((request_length w i.val a.1 a.2).trans (by omega))

theorem charge_bound {p : ℕ} (w : Message) (B : Circuit p) :
    D.charge w B ≤ D.shape.budget w.length + 2*p + B.depth * (10*(p+1)^3) +
      B.depth * (10*p^3) +
      B.depth * (10*(p+1)^3) * D.enable.budget (B.depth + 2*w.length + 3*p + 6) := by
  let b := D.enable.budget (B.depth + 2*w.length + 3*p + 6)
  refine Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (D.shape.cost_le le_rfl) le_rfl)
      B.size_le) le_rfl) ?_
  calc
    _ ≤ ∑ _ : Fin B.depth, (wiring p).length * b :=
      Finset.sum_le_sum fun i _ => D.sweep_bound w i
    _ = B.size * b := by simp [CircuitGates.Circuit.size,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right b B.size_le

theorem polynomial (input : Fits r u) (Q : Poly r q)
    (T : Poly r (fun x => (C x).depth)) :
    Poly r (fun x => D.charge (u x) (C x)) := by
  have sites := T.mul ((const r 10).mul ((Q.add (const r 1)).pow 3))
  have scan := T.mul ((const r 10).mul (Q.pow 3))
  have query := ((T.add ((const r 2).mul input)).add ((const r 3).mul Q)).add (const r 6)
  have total := ((((D.shape.budget_poly input).add
    ((const r 2).mul Q)).add sites).add scan).add (sites.mul (D.enable.budget_poly query))
  exact total.mono fun x => D.charge_bound _ _

end Driver
end OwfCommit.CircuitSimulatorDriver
