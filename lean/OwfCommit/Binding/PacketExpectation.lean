import OwfCommit.Commitment.AdaptiveMask
import OwfCommit.Commitment.SharedHiding

/-!
# Expected scores for adaptive masking

A test of the public packet distribution has the same expectation as a direct execution with
independent uniform pad and seed. The calculation keeps the probability of continuing after
each exchange.
-/
namespace OwfCommit.PacketExpectation

open AdaptiveMask HonestOpening MaskHiding SharedHiding

noncomputable section

private theorem mask_cancel {n : ℕ} (d σ : Bits n) :
    maskString (maskString d σ) σ = d := by
  funext i
  change ((d i).xor (σ i)).xor (σ i) = d i
  cases d i <;> cases σ i <;> rfl

private def maskedContext {V : Type*} {n : ℕ} (σ : Bits n) :
    (V × Bits n) ≃ (V × Bits n) where
  toFun z := (z.1, maskString z.2 σ)
  invFun z := (z.1, maskString z.2 σ)
  left_inv z := Prod.ext rfl (mask_cancel z.2 σ)
  right_inv z := Prod.ext rfl (mask_cancel z.2 σ)

private theorem packetGiven_expectation {X Y S : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype S] [Nonempty S] (H : X → Y) (h : S → X → Bool) (b : Bool) (x : X)
    (score : Y × S × Bool → ℝ) :
    (∑ z, packetGiven H h b x z * score z) =
      mean (fun s => score (H x,s,b.xor (h s x))) := by
  have hy (y : Y) :
      (∑ s : S, ∑ d : Bool, packetGiven H h b x (y,s,d) * score (y,s,d)) =
        if H x = y then mean (fun s => score (y,s,b.xor (h s x))) else 0 := by
    by_cases he : H x = y
    · simp only [packetGiven, he, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, mean, Finset.mul_sum]
    · simp [packetGiven, he]
  simp only [Fintype.sum_prod_type, hy, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {V K Y S : Type*} [Fintype V] [Fintype K] [Fintype Y] [DecidableEq Y]
  [Fintype S] [Nonempty S] {n : ℕ}

omit [Fintype V] in
private theorem packet_expectation (R : Policy (V × Bits n) K Y)
    (H : K → Bits n → Y) (h : S → Bits n → Bool) (b : Bool) (c : V × Bits n) (σ : Bits n)
    (test : (V × Bits n) × K × Y × S × Bool → ℝ) :
    (∑ z, packet R H h b c σ z * test (c,z)) =
      mean (fun seed => ∑ k, R.key c k *
        (R.keep c k (H k σ) * test (c,k,H k σ,seed,b.xor (h seed σ)))) := by
  rw [Fintype.sum_prod_type, mean_sum]
  apply Finset.sum_congr rfl
  intro k _
  let score (z : Y × S × Bool) := R.key c k * (R.keep c k z.1 * test (c,k,z))
  calc
    _ = ∑ z, packetGiven (H k) h b σ z * score z := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [packet, score]
      ring
    _ = _ := packetGiven_expectation (H k) h b σ score

private theorem context_expectation (p : V × Bits n → ℝ) (σ : Bits n)
    (f : V × Bits n → ℝ) :
    (∑ c, masked p (c,σ) * f c) =
      (Fintype.card (Bits n) : ℝ)⁻¹ * ∑ z, p z * f (z.1, maskString z.2 σ) := by
  calc
    _ = ∑ z, masked p (maskedContext σ z, σ) * f (maskedContext σ z) :=
      ((maskedContext σ).sum_comp (fun c => masked p (c,σ) * f c)).symm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change p (z.1, maskString (maskString z.2 σ) σ) / (Fintype.card (Bits n) : ℝ) *
        f (z.1, maskString z.2 σ) = _
      rw [mask_cancel, Prod.mk.eta]
      ring

/-- Testing the public packet law agrees with executing the adaptive exchanges in order,
    after independently drawing the pad and seed. The equality keeps abort weights. -/
theorem branch_expectation (R : Policy (V × Bits n) K Y)
    (H : K → Bits n → Y) (h : S → Bits n → Bool) (p : V × Bits n → ℝ) (b : Bool)
    (test : (V × Bits n) × K × Y × S × Bool → ℝ) :
    (∑ z, branch R H h p b z * test z) =
      mean (fun σ : Bits n => mean (fun seed : S => ∑ z : V × Bits n,
        p z * ∑ k, R.key (z.1,maskString z.2 σ) k *
          (R.keep (z.1,maskString z.2 σ) k (H k σ) *
            test ((z.1,maskString z.2 σ),k,H k σ,seed,b.xor (h seed σ))))) := by
  let score (σ : Bits n) (c : V × Bits n) (s : S) := ∑ k, R.key c k *
    (R.keep c k (H k σ) * test (c,k,H k σ,s,b.xor (h s σ)))
  have packets : (∑ z, branch R H h p b z * test z) =
      ∑ c, ∑ σ, masked p (c,σ) * mean (score σ c) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    simp only [branch, applyKernel, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [packet_expectation]
  rw [packets, Finset.sum_comm]
  simp_rw [context_expectation]
  rw [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact (mean_mul (p z) (score σ (z.1, maskString z.2 σ))).symm

end
end OwfCommit.PacketExpectation
