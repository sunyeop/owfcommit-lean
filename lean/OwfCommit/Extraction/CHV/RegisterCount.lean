import OwfCommit.Extraction.CHV.FullSpaceNode

/-! Count the qubits needed by the common row workspace from its actual
fine paths. One padded register at each depth can serve all the classical
histories at that depth. These are space bounds; no synthesis assumption
is used to infer a gate count. -/
namespace OwfCommit.CHVRegisterCount
open HeavyParentInstrument CHVFullSpaceNode
open scoped Classical
noncomputable section

variable {d w : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

theorem dimension_bound (p k : ℕ) (paths : ∀ h, Fintype.card (P h).Path ≤ 2^p)
    (kraus : ∀ h a, (P h).instrument.rank a ≤ 2^k) : workspaceDim P ≤ 2^(w+p+k+1) := by
  change Fintype.card (Option (Σ h, Σ a : (P h).Path, Fin ((P h).instrument.rank a))) ≤ _
  rw [Fintype.card_option,Fintype.card_sigma]
  have bound (h : Bits w) : Fintype.card (Σ a : (P h).Path, Fin ((P h).instrument.rank a)) ≤ 2^p * 2^k := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : (P h).Path, 2^k := Finset.sum_le_sum fun a _ => by simpa using kraus h a
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^k) (paths h)
  have all : (∑ h, Fintype.card (Σ a : (P h).Path, Fin ((P h).instrument.rank a))) ≤ 2^(w+p+k) := by
    calc
      _ ≤ ∑ _ : Bits w, 2^p * 2^k := Finset.sum_le_sum fun h _ => bound h
      _ = _ := by simp [Bits,pow_add,mul_assoc]
  rw [pow_succ]
  have : 0 < 2^(w+p+k) := by positivity
  omega

theorem row_qubits (p k : ℕ) (paths : ∀ h, Fintype.card (P h).Path ≤ 2^p)
    (kraus : ∀ h a, (P h).instrument.rank a ≤ 2^k) :
    Nat.clog 2 (workspaceDim P) ≤ w+p+k+1 :=
  Nat.clog_le_of_le_pow (dimension_bound P p k paths kraus)

/-- Hilbert-space dimension of one bit register per depth. -/
theorem bank_dimension {m : ℕ} (budget : Fin m → ℕ) :
    Fintype.card ((i : Fin m) → Bits (budget i)) = 2^(∑ i, budget i) := by
  simp [Fintype.card_pi,Bits,Finset.prod_pow_eq_pow_sum]

/-- A single bank fits all row calls, even when the number of possible
transcripts is large. Individual rows embed into their depth's bit register. -/
def address {p k : ℕ} (paths : ∀ h, Fintype.card (P h).Path ≤ 2^p)
    (kraus : ∀ h a, (P h).instrument.rank a ≤ 2^k) :
    Workspace P ↪ Bits (w+p+k+1) :=
  (Fintype.equivFin _).toEmbedding.trans
    ((Fin.castLEEmb (dimension_bound P p k paths kraus)).trans (PermutationDecoder.binary _).symm.toEmbedding)

theorem bank_qubits {m a b : ℕ} (budget : Fin m → ℕ) (fits : ∀ i, budget i ≤ a) (depth : m ≤ b) :
    (∑ i, budget i) ≤ b*a :=
  (Finset.sum_le_sum fun i _ => fits i).trans (by simpa using Nat.mul_le_mul_right a depth)

end
end OwfCommit.CHVRegisterCount
