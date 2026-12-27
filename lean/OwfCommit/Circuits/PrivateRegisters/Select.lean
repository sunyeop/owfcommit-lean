import OwfCommit.Circuits.Control.FeedforwardCode
import OwfCommit.Circuits.Simulation.SimulatorAccess
import OwfCommit.Simulation.RoundInput.Dimension
import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Simulation.SourceSimulator

/-!
# Selecting the graph simulator from a public binary dimension

The input is the self-delimiting dimension field already used in
round queries. The first output bit indicates whether the given
dimension is a qubit dimension. The remaining unary field gives the
number of qubits to pass to the graph algorithm. A false bit invokes
the one-dimensional algorithm and leaves the original private register
aside. The selector receives no private state or reference.
-/
namespace OwfCommit.PrivateDimension

open NPRowCodec (encodeNat encodeNat_length)
open StackProgramUnary (ones)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmJoin (digits number)
open WordAlgorithmPredicate (iteWord)
open GateArithmeticPacket (cat)
open UniformTuringMachine (Polynomial Runs)
open Turing

open private OwfCommit.RoundInput.log_succ from OwfCommit.Arguments.Verifiers.RoundInput
open private OwfCommit.SourceSimulator.sum_bound from OwfCommit.Simulation.SourceSimulator

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000

def selectedWidth (d : ℕ) : ℕ := if 2^Nat.clog 2 d = d then Nat.clog 2 d else 0

def selection (d : ℕ) : Message :=
  decide (2^Nat.clog 2 d = d) :: ones (selectedWidth d)

theorem selectedWidth_le (d : ℕ) : selectedWidth d ≤ Nat.clog 2 d := by
  unfold selectedWidth
  split <;> simp

theorem selected_dimension (d : ℕ) :
    2^selectedWidth d = if 2^Nat.clog 2 d = d then d else 1 := by
  unfold selectedWidth
  split <;> simp_all

theorem selection_active {d : ℕ} (h : 2^Nat.clog 2 d = d) :
    selection d = true :: ones (Nat.clog 2 d) := by
  simp [selection,selectedWidth,h]

theorem selection_idle {d : ℕ} (h : 2^Nat.clog 2 d ≠ d) :
    selection d = [false] := by
  simp [selection,selectedWidth,h,ones]

theorem selection_zero : selection 0 = [false] :=
  selection_idle (by positivity)

theorem selection_power (p : ℕ) : selection (2^p) = true :: ones p := by
  simp [selection,selectedWidth,Nat.clog_pow _ _ Nat.one_lt_two]

theorem selection_one : selection 1 = [true] := by
  simpa [ones] using selection_power 0

/-- The qubit count alone loses the distinction even for positive
dimensions. In particular both three and four need two qubits. -/
theorem no_width_only (f : ℕ → Bool) :
    ¬ ∀ d : ℕ, 0 < d → f (Nat.clog 2 d) = decide (2^Nat.clog 2 d = d) := by
  intro h
  have a := h 3 (by decide)
  have b := h 4 (by decide)
  have l : Nat.clog 2 3 = 2 := by
    have lo := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (show 2^1 < 3 by decide)
    have hi := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (show 3 ≤ 2^2 by decide)
    omega
  rw [l] at a
  rw [show Nat.clog 2 4 = 2 from Nat.clog_pow 2 2 Nat.one_lt_two] at b
  exact absurd (a.symm.trans b) (by decide)

section Input
variable {X : Type} {r d : X → ℕ} {u tail : X → Message}

theorem compute_selection (F : Fits r u)
    (D : Computes r u (fun x => RoundInputCodeBinary.repr (d x))) :
    Computes r u (fun x => selection (d x)) := by
  have flag := RoundInputCodeDimension.supported F D
  have width := RoundInputCodeDimension.precision F D
  have chosen : Computes r u (digits fun x => selectedWidth (d x)) := by
    apply (iteWord F flag width (number F 0)).output
    intro x
    simp only [digits,selectedWidth,apply_ite ones]
  exact cat F flag chosen

/-- A public dimension followed by arbitrary additional fields. -/
theorem compute_field (F : Fits r u)
    (D : Computes r u (fun x => encodeNat (d x) ++ tail x)) :
    Computes r u (fun x => selection (d x)) :=
  compute_selection F (ArgumentImplementationFields.natural F D).1

end Input

theorem dimension_length (d : ℕ) : (encodeNat d).length ≤ 2*(Nat.clog 2 d+1)+1 := by
  rw [encodeNat_length]
  have := OwfCommit.RoundInput.log_succ d
  omega

theorem dimension_fits : Fits (Nat.clog 2) encodeNat := by
  refine ⟨3,1,fun d => (dimension_length d).trans ?_⟩
  rw [pow_one]
  omega

theorem raw_selection : Polynomial (Nat.clog 2) RoundInputCodeBinary.repr selection := by
  have F : Fits (Nat.clog 2) RoundInputCodeBinary.repr := by
    refine ⟨1,1,fun d => ?_⟩
    simp only [RoundInputCodeBinary.length,one_mul,pow_one]
    exact OwfCommit.RoundInput.log_succ d
  exact (CircuitFeedforward.poly_iff F).mpr
    (compute_selection (d := id) F (identity _ _))

theorem selection_computes {r : ℕ → ℕ} (F : Fits r encodeNat) :
    Computes r encodeNat selection := by
  apply compute_field (d := id) (tail := fun _ => []) F
  simpa using identity r encodeNat

theorem framed_selection : Polynomial (Nat.clog 2) encodeNat selection :=
  (CircuitFeedforward.poly_iff dimension_fits).mpr (selection_computes dimension_fits)

/--
A polynomial-time classical machine that selects a simulation branch from
the binary private dimension. Its running time is bounded on every input
word, including malformed encodings.
-/
structure Selector where
  answer : Message → Message
  correct : ∀ d, answer (encodeNat d) = selection d
  steps : ℕ → ℕ
  polynomial : Poly id steps
  writer : ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ),
    Finite Λ ∧ ∀ u, Runs M u (answer u) (steps u.length)

theorem has_selector : Nonempty Selector := by
  have F : Fits (fun d => (encodeNat d).length) encodeNat := self _
  obtain ⟨f,P,ok⟩ := CircuitSimulatorMask.extension (selection_computes F)
  obtain ⟨Λ,I,M,fin,c,k,h⟩ := (UniformTuringMachine.nand_iff f).mpr P.direct
  exact ⟨⟨f,ok,fun n => c*(n+1)^k,⟨c,k,fun _ => le_rfl⟩,Λ,I,M,fin,h⟩⟩

noncomputable def selector : Selector := Classical.choice has_selector

namespace Selector
variable (C : Selector)

def time (d : ℕ) := C.steps (encodeNat d).length

theorem implementation :
    ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ),
      Finite Λ ∧ ∀ d, Runs M (encodeNat d) (selection d) (C.time d) := by
  obtain ⟨Λ,I,M,fin,h⟩ := C.writer
  refine ⟨Λ,I,M,fin,fun d => ?_⟩
  rw [← C.correct]
  exact h _

/-- Charge both field transfers as well as the full TM0 run. -/
def charge (d : ℕ) := (encodeNat d).length + C.time d + (selection d).length

theorem cost : Poly (Nat.clog 2) C.charge :=
  (Poly.add dimension_fits (C.polynomial.compose
    (a := fun d => (encodeNat d).length) dimension_fits)).add
      (framed_selection.length dimension_fits)

theorem charge_bound : ∃ c k : ℕ, ∀ n x d,
    C.charge d ≤ c * (SourceSimulator.inputSize n x d)^k := by
  obtain ⟨c,k,h⟩ := C.cost
  refine ⟨c,k,fun n x d => (h d).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ k))⟩
  unfold SourceSimulator.inputSize
  omega

theorem total {V S : Type} {F : V → S} {time : S → ℕ → Message → ℕ → ℕ}
    (H : SourceSimulator.Polynomial F time) :
    SourceSimulator.Polynomial F (fun A n x d => time A n x d + C.charge d) := by
  intro A
  let I := ℕ × Message × ℕ
  let z := fun i : I => SourceSimulator.inputSize i.1 i.2.1 i.2.2
  obtain ⟨a,k,h⟩ := H A
  obtain ⟨b,l,g⟩ := C.charge_bound
  obtain ⟨u,t,e⟩ := OwfCommit.SourceSimulator.sum_bound (z := z)
    (f := fun i => time (F A) i.1 i.2.1 i.2.2) (g := fun i => C.charge i.2.2)
    (fun _ => Nat.succ_pos _) ⟨a,k,fun _ => h _ _ _⟩ ⟨b,l,fun _ => g _ _ _⟩
  exact ⟨u,t,fun n x d => e (n,x,d)⟩

end Selector
end OwfCommit.PrivateDimension
