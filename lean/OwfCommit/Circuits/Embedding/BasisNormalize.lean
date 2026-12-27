import OwfCommit.Circuits.Embedding.BasisNormalizeLaw
import OwfCommit.Circuits.Embedding.BasisNormalizeUniform

/-!
# A fixed flag and contiguous answer convention for plain quantum circuits

All output probabilities, including rejection, are preserved for every
image. There is no change in the number, order or orientation of the
physical gates. The compiler uses n + 1 additional wires and the writer
still takes only the unary security parameter.
-/
namespace OwfCommit.CircuitBasis

open WordAlgorithmGrowth (Poly)
open Normalize (normalized)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {d : ℕ → ℕ}

namespace Family

variable (B : Family d)

/-- Normalize the readout convention without a hypothesis on the old
offsets, the old width or the length of the image. -/
theorem normalized_run : (normalized B).run = B.run := by
  funext n y
  exact Normalize.distribution B.readout n (B.data n) (ports d B.reserve n) (B.ancilla n)
    (B.initial n y) (B.word n)

theorem normalized_gates (n : ℕ) :
    ((normalized B).word n).length = (B.word n).length :=
  Normalize.gates B.readout n (B.data n) _ (B.word n)

theorem normalized_wires (n : ℕ) : (normalized B).wires n = n+1+B.wires n := by
  change n+1+B.data n + (ports d B.reserve n + B.ancilla n) =
    n+1 + (B.data n + (ports d B.reserve n + B.ancilla n))
  exact Nat.add_assoc ..

theorem normalize_cost :
    ∃ C : Family d, C.readout = ⟨0,1⟩ ∧ (∀ n, n+1 ≤ C.data n) ∧ C.run = B.run ∧
      (∀ n, (C.word n).length = (B.word n).length ∧ C.wires n = n+1+B.wires n) ∧
      C.reserve = B.reserve ∧ C.ancilla = B.ancilla ∧ Poly id C.cost :=
  ⟨normalized B,rfl,fun n => Nat.le_add_right (n+1) (B.data n),B.normalized_run,
    fun n => ⟨B.normalized_gates n,B.normalized_wires n⟩,rfl,rfl,(normalized B).polynomial⟩

theorem normalize :
    ∃ C : Family d, C.readout = ⟨0,1⟩ ∧ (∀ n, n+1 ≤ C.data n) ∧ C.run = B.run := by
  obtain ⟨C,R,D,H,_⟩ := B.normalize_cost
  exact ⟨C,R,D,H⟩

end Family

/-- Fixing the readout convention leaves the set of entire output laws
unchanged, simultaneously across all security parameters. -/
theorem normalized_law_iff (p : InverterLaw d) :
    (∃ B : Family d, B.readout = ⟨0,1⟩ ∧ (∀ n, n+1 ≤ B.data n) ∧ B.run = p) ↔
      ∃ B : Family d, B.run = p := by
  constructor
  · rintro ⟨B,_,_,h⟩
    exact ⟨B,h⟩
  · rintro ⟨B,rfl⟩
    exact B.normalize

theorem normalized_oneWay_iff (f : FunctionFamily d) :
    OneWay f ↔ ∀ B : Family d, B.readout = ⟨0,1⟩ → (∀ n, n+1 ≤ B.data n) →
      Negligible (inversionProbability f B.run) := by
  constructor
  · exact fun H B _ _ => H B
  · intro H B
    obtain ⟨C,port,fit,same⟩ := B.normalize
    rw [← same]
    exact H C port fit

end
end OwfCommit.CircuitBasis
