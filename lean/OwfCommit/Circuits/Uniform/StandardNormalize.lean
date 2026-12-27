import OwfCommit.Circuits.Uniform.Standard
import OwfCommit.Circuits.Embedding.BasisNormalize

/-!
# Normalizing the output ports of the image-only model

Substitute the addresses in each instruction. The resulting circuit
returns its flag on wire zero and its n candidate bits on wires one
through n, even if the original flag was missing or overlapped its
candidate field. In those cases the new flag remains zero.
-/
namespace OwfCommit.CircuitStandard

open CircuitTMReverse (unary_generator)
open CircuitBasis (Family born front ports)
open CircuitBasis.Normalize (normalized)
open UniformInverter (Readout)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {d : ℕ → ℕ}

/-- Switch the *description writer* without changing any wire or gate.
These translations keep the image-only input convention on the circuit side. -/
def board (A : Circuit d) : Family d :=
  ⟨A.reserve,A.data,A.ancilla,A.readout,A.word,A.uniform.stack.choose,A.uniform.stack.choose_spec⟩

def circuit (B : Family d) : Circuit d :=
  ⟨B.data,B.reserve,B.ancilla,B.readout,B.word,unary_generator (M := B.writer) B.emits⟩

namespace Circuit

variable (A : Circuit d)

def measure (n : ℕ) (y : Bits (d n)) : PMF (Fin (2^(A.data n))) :=
  (born (A.data n) (A.ancilla n) (image (d := d) A.reserve n y) (A.word n)).map
    (front (A.data n) (ports d A.reserve n) (A.ancilla n))

theorem run_eq (n : ℕ) (y : Bits (d n)) :
    A.run n y = (A.measure n y).map (A.readout.read n (A.data n)) := by
  rw [measure,run,PMF.map_comp]

def routed : Circuit d := circuit (normalized (board A))

theorem routed_run : A.routed.run = A.run := by
  funext n y
  rw [run_eq,run_eq]
  exact CircuitBasis.Normalize.distribution A.readout n (A.data n)
    (ports d A.reserve n) (A.ancilla n) (image (d := d) A.reserve n y) (A.word n)

theorem normalize :
    ∃ B : Circuit d, B.readout = ⟨0,1⟩ ∧ (∀ n, n+1 ≤ B.data n) ∧ B.run = A.run ∧
      ∀ n, (B.word n).length = (A.word n).length ∧ B.wires n = n+1+A.wires n :=
  ⟨A.routed,rfl,fun n => Nat.le_add_right (n+1) (A.data n),A.routed_run,
    fun n => ⟨(board A).normalized_gates n,(board A).normalized_wires n⟩⟩

end Circuit

theorem normalized_law_iff (p : InverterLaw d) :
    (∃ A : Circuit d, A.readout = ⟨0,1⟩ ∧ (∀ n, n+1 ≤ A.data n) ∧ A.run = p) ↔
      ∃ A : Circuit d, A.run = p := by
  constructor
  · rintro ⟨A,_,_,rfl⟩
    exact ⟨A,rfl⟩
  · rintro ⟨A,rfl⟩
    obtain ⟨B,port,size,h,_⟩ := A.normalize
    exact ⟨B,port,size,h⟩

theorem normalized_oneWay_iff (f : FunctionFamily d) :
    OneWay f ↔ ∀ A : Circuit d, A.readout = ⟨0,1⟩ → (∀ n, n+1 ≤ A.data n) →
      Negligible (inversionProbability f A.run) := by
  constructor
  · exact fun h A _ _ => h A
  · intro h A
    obtain ⟨B,port,size,eq,_⟩ := A.normalize
    rw [← eq]
    exact h B port size

end
end OwfCommit.CircuitStandard
