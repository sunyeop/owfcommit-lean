import OwfCommit.Circuits.Transcript.Recover
import OwfCommit.Circuits.Simulation.SimulatorGraph
import OwfCommit.Circuits.Frontier.Device
import OwfCommit.Simulation.SourceSimulator

/-!
# The source simulator clock with a private transcript bank

Allocate the bank after adjoining the public statement register. The
decision to allocate uses the original graph size. The graph algorithm
is then charged at the enlarged private dimension. One initialization
and one readout are charged per bank qubit. All bounds are in terms of
the original source input, with no dependence on a reference dimension.
-/
namespace OwfCommit.TranscriptCircuit

open ArgumentReduction HamiltonianProtocol
open CircuitSimulator (Algorithm)
open FrontierCircuit (Device)
open WordAlgorithmGrowth (Poly self const)
open SourceSimulator (inputSize registerCost)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2600

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  (c k : ℕ)

def originalSize (n : ℕ) (x : Message) (d : ℕ) :=
  SimulatorCost.size n (D.target n x).vertices (d * StatementRegister.width x)

def extent (n : ℕ) (x : Message) (d : ℕ) := bankWidth c k n (originalSize D n x d)

def enlargedClock (A : Algorithm) (n : ℕ) (x : Message) (d : ℕ) :=
  K.graphTime D.program n x + registerCost x + 2 * extent D c k n x d +
    A.clock n (D.target n x).vertices (D.target n x).graph
      ((d * StatementRegister.width x) * 2^(extent D c k n x d))

theorem enlarged_size_le (n : ℕ) (x : Message) (d : ℕ) :
    SimulatorCost.size n (D.target n x).vertices
        ((d * StatementRegister.width x) * 2^(extent D c k n x d)) ≤
      originalSize D n x d + extent D c k n x d := by
  have le : Nat.clog 2 ((d * StatementRegister.width x) * 2^(extent D c k n x d)) ≤
      Nat.clog 2 (d * StatementRegister.width x) + extent D c k n x d := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two _)
  unfold originalSize SimulatorCost.size
  omega

/-- Positive dimensions gain exactly the bank width in qubits. The
inequality above also handles the zero-dimensional input to the clock. -/
theorem enlarged_size_eq (n : ℕ) (x : Message) {d : ℕ} (pos : 0 < d) :
    SimulatorCost.size n (D.target n x).vertices
        ((d * StatementRegister.width x) * 2^(extent D c k n x d)) =
      largeSize c k n (originalSize D n x d) := by
  have shift (a b : ℕ) (p : 0 < a) : Nat.clog 2 (a * 2^b) = Nat.clog 2 a + b := by
    induction b with
    | zero => simp
    | succ b ih =>
      have hp : 0 < a * 2^b := Nat.mul_pos p (by positivity)
      rw [pow_succ,← Nat.mul_assoc,Nat.clog_of_one_lt Nat.one_lt_two
        (show 1 < a * 2^b * 2 by omega),show (a * 2^b * 2 + 2 - 1) / 2 = a * 2^b by omega,
        ih,Nat.add_assoc]
  have p : 0 < d * StatementRegister.width x := by
    rw [StatementRegister.width_eq_pow]
    positivity
  change _ = originalSize D n x d + extent D c k n x d
  unfold originalSize SimulatorCost.size
  rw [shift _ _ p]
  omega

private abbrev Data := ℕ × Message × ℕ
private def measure (i : Data) := i.1 + i.2.1.length + Nat.clog 2 i.2.2
private abbrev OnInput (f : ℕ → Message → ℕ → ℕ) :=
  Poly measure (fun i => f i.1 i.2.1 i.2.2)

private theorem onInput_iff (f : ℕ → Message → ℕ → ℕ) :
    OnInput f ↔ ∃ a b : ℕ, ∀ n x d, f n x d ≤ a*(inputSize n x d)^b := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun n x d => h (n,x,d)⟩
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun i => h i.1 i.2.1 i.2.2⟩

private theorem parameter : Poly measure Prod.fst :=
  (self measure).mono fun i => by unfold measure; omega

/-- The standard wrapper already charges the reduction and statement
register. Applying it to the linear graph clock estimates the input
size supplied to the bank allocator at the same time. -/
private theorem baseline :
    OnInput (fun n x d => K.graphTime D.program n x + registerCost x + originalSize D n x d) := by
  let g := fun (_ : Unit) (n h : ℕ) (_ : Graph h) (d : ℕ) => SimulatorCost.size n h d
  have p : SimulatorCost.Polynomial (id : Unit → Unit) g :=
    fun _ => ⟨1,1,fun _ _ _ _ => by simp [g]⟩
  exact (onInput_iff _).mpr ((SourceSimulator.registerClock D g).polynomial p ())

private theorem original_input : OnInput (originalSize D) :=
  (baseline D).mono fun _ => Nat.le_add_left _ _

theorem originalSize_poly :
    ∃ a b : ℕ, ∀ n x d, originalSize D n x d ≤ a*(inputSize n x d)^b :=
  (onInput_iff _).mp (original_input D)

theorem source_capacity_poly :
    ∃ a b : ℕ, ∀ n x d, capacity c k (originalSize D n x d) ≤ a*(inputSize n x d)^b :=
  (onInput_iff _).mp (capacity_poly c k (original_input D))

private theorem extent_input : OnInput (extent D c k) :=
  bankWidth_poly c k parameter (original_input D)

theorem extent_poly :
    ∃ a b : ℕ, ∀ n x d, extent D c k n x d ≤ a*(inputSize n x d)^b :=
  (onInput_iff _).mp (extent_input D c k)

theorem enlarged_polynomial_for {V : Type} {F : V → Algorithm}
    (H : SimulatorCost.Polynomial F Algorithm.clock) :
    SourceSimulator.Polynomial F (enlargedClock D c k) := by
  intro v
  obtain ⟨a,b,h⟩ := H v
  have basic : Poly measure (fun i => K.graphTime D.program i.1 i.2.1 + registerCost i.2.1) :=
    (baseline D).mono fun _ => Nat.le_add_right _ _
  have front := basic.add ((const measure 2).mul (extent_input D c k))
  have dimension := (original_input D).add (extent_input D c k)
  apply (onInput_iff _).mp
  apply (front.add ((const measure a).mul (dimension.pow b))).mono
  intro i
  unfold enlargedClock
  apply Nat.add_le_add_left
  exact (h _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (enlarged_size_le D c k i.1 i.2.1 i.2.2) _))

theorem enlarged_polynomial {F : Device → Algorithm}
    (H : SimulatorCost.Polynomial F Algorithm.clock) :
    SourceSimulator.Polynomial F (enlargedClock D c k) :=
  enlarged_polynomial_for D c k H

theorem enlarged_algorithm {V : Type} (F : V → Algorithm) :
    SourceSimulator.Polynomial F (enlargedClock D c k) :=
  enlarged_polynomial_for D c k (fun v => (F v).clock_poly)

variable (extra : ℕ → ℕ → ℕ)

def extraClock (A : Algorithm) (n : ℕ) (x : Message) (d : ℕ) :=
  enlargedClock D c k A n x d + extra n (capacity c k (originalSize D n x d))

theorem postprocessing_poly
    (E : ∃ a b : ℕ, ∀ n B, extra n B ≤ a*(n+B+1)^b) :
    ∃ a b : ℕ, ∀ n x d, extra n (capacity c k (originalSize D n x d)) ≤
      a*(inputSize n x d)^b := by
  obtain ⟨a,b,h⟩ := E
  have m := (parameter.add (capacity_poly c k (original_input D))).add (const measure 1)
  apply (onInput_iff _).mp
  exact ((const measure a).mul (m.pow b)).mono fun _ => h _ _

theorem extra_polynomial {V : Type} {F : V → Algorithm}
    (H : SimulatorCost.Polynomial F Algorithm.clock)
    (E : ∃ a b : ℕ, ∀ n B, extra n B ≤ a*(n+B+1)^b) :
    SourceSimulator.Polynomial F (extraClock D c k extra) := by
  intro v
  have t := (onInput_iff _).mpr (enlarged_polynomial_for D c k H v)
  have p := (onInput_iff _).mpr (postprocessing_poly D c k extra E)
  exact (onInput_iff _).mp (t.add p)

theorem extra_algorithm {V : Type} (F : V → Algorithm)
    (E : ∃ a b : ℕ, ∀ n B, extra n B ≤ a*(n+B+1)^b) :
    SourceSimulator.Polynomial F (extraClock D c k extra) :=
  extra_polynomial D c k extra (fun v => (F v).clock_poly) E

end
end OwfCommit.TranscriptCircuit
