import OwfCommit.Quantum.KrausEquality

/-! Changing the basis or adding redundant labels in a discarded environment
does not change the measured branch. The relation is tested on Kraus amplitudes. -/
namespace OwfCommit.KrausAmplitude
open Matrix RewindCircuit KrausEquality

variable {d e : ℕ} {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
noncomputable section

def amplitudes (K : α → Rect d e) : Matrix (Fin e × Fin d) α ℂ :=
  fun ai k => K k ai.1 ai.2

theorem gram_entry (K : α → Rect d e) (x y : Fin e × Fin d) :
    (amplitudes K * (amplitudes K)ᴴ) x y =
    privateAction K (Matrix.single x.2 y.2 1) x.1 y.1 := by
  rw [privateAction_matrixUnit]
  rfl

theorem gram_iff (K : α → Rect d e) (L : β → Rect d e) :
    amplitudes K * (amplitudes K)ᴴ = amplitudes L * (amplitudes L)ᴴ ↔
    ∀ i j, privateAction K (Matrix.single i j 1) = privateAction L (Matrix.single i j 1) := by
  constructor
  · intro eq i j
    ext a b : 1
    exact (gram_entry K (a,i) (b,j)).symm.trans ((congrFun (congrFun eq (a,i)) (b,j)).trans (gram_entry L (a,i) (b,j)))
  · intro eq
    ext x y : 1
    rw [gram_entry,gram_entry,eq]

/-- The two lists of discarded amplitudes can be placed in one environment.
Each embedding is isometric; their original lengths can differ. -/
theorem commonEnvironment (K : α → Rect d e) (L : β → Rect d e)
    [DecidableEq α] [DecidableEq β]
    (R : Matrix α γ ℂ) (S : Matrix β γ ℂ) (hR : R * Rᴴ = 1) (hS : S * Sᴴ = 1)
    (same : amplitudes K * R = amplitudes L * S) :
    ∀ i j, privateAction K (Matrix.single i j 1) = privateAction L (Matrix.single i j 1) := by
  apply (gram_iff K L).mp
  calc
    _ = (amplitudes K * R) * (amplitudes K * R)ᴴ := by
      rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc _ Rᴴ, Matrix.mul_assoc _ R Rᴴ,hR,Matrix.mul_one]
    _ = (amplitudes L * S) * (amplitudes L * S)ᴴ := by rw [same]
    _ = _ := by rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc _ Sᴴ, Matrix.mul_assoc _ S Sᴴ,hS,Matrix.mul_one]

/-- A finite common list suffices for channel agreement even when one
description records more outcomes than the other. -/
def Related {m n : ℕ} (K : Fin m → Rect d e) (L : Fin n → Rect d e) : Prop :=
  ∃ (b : ℕ) (R : Matrix (Fin m) (Fin b) ℂ) (S : Matrix (Fin n) (Fin b) ℂ),
    R*Rᴴ = 1 ∧ S*Sᴴ = 1 ∧ amplitudes K * R = amplitudes L * S

theorem Related.matrixUnits {m n : ℕ} {K : Fin m → Rect d e} {L : Fin n → Rect d e} (h : Related K L) :
    ∀ i j, privateAction K (Matrix.single i j 1) = privateAction L (Matrix.single i j 1) := by
  obtain ⟨b,R,S,r,s,equal⟩ := h
  exact commonEnvironment K L R S r s equal

/-- Appending zero Kraus operators leaves every private and entangled input unchanged. -/
theorem padZero (K : α → Rect d e) (z : Type*) [Fintype z] {r : ℕ}
    (ρ : Operator (d*r)) :
    flattenedAction (Sum.elim K (fun _ : z => 0)) ρ = flattenedAction K ρ := by
  apply flattened_eq_of_matrixUnits
  intro i j
  ext a b : 1
  simp only [privateAction_matrixUnit,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,
    star_zero,mul_zero,Finset.sum_const_zero,add_zero]
end
end OwfCommit.KrausAmplitude
