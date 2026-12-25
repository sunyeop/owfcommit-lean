import V19PadProofInput

/-! Choose a strictly increasing public polynomial large enough for both the original output and the cubic lower bound. -/
namespace OwfCommit.V19LengthProofSize

open V19PooledInverterSynthesis (Polynomial)
open V19FairTapeMachine (WidthCode)
open V19PaddedFairTape (cap controller cap_poly)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Size (d : ℕ → ℕ) where
  v : ℕ → ℕ
  program : WidthCode v
  small : Polynomial v
  increasing : StrictMono v
  output : ∀ n, d n ≤ v n
  cube : ∀ n, (n+1)^3 ≤ v n

variable {d : ℕ → ℕ}

theorem input (S : Size d) (n : ℕ) : n ≤ S.v n := by
  have h := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ 3 by omega)
  rw [pow_one] at h
  exact (Nat.le_succ n).trans (h.trans (S.cube n))

theorem exists_size (h : Polynomial d) : Nonempty (Size d) := by
  obtain ⟨c,k,le⟩ := h
  refine ⟨⟨cap (c+1) (k+3),controller _ _,cap_poly _ _,?_,?_,?_⟩⟩
  · apply strictMono_nat_of_lt_succ
    intro n
    unfold cap
    gcongr
    omega
  · intro n
    exact (le n).trans (Nat.mul_le_mul (Nat.le_succ c)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro n
    apply (Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 3 ≤ k+3 by omega)).trans
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

end OwfCommit.V19LengthProofSize
