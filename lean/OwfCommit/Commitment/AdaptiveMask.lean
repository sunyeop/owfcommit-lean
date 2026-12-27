import OwfCommit.Commitment.MaskHiding

/-!
# Hiding under adaptive key and branch choices

The receiver chooses a key after seeing the mask and may stop after seeing the hash image.
Both bits give the same total mass to the continuing branch. The distinguishing gap is at
most twice the initial uniformity error plus the masking error.
-/
namespace OwfCommit.AdaptiveMask

open MaskHiding
noncomputable section

private abbrev TV {α : Type*} [Fintype α] := @totalVariation α _

private theorem triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    TV p r ≤ TV p q + TV q r := by
  unfold TV totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _) (by norm_num)

/-- Push each public context through its own substochastic transition. -/
def applyKernel {C X Y : Type*} [Fintype X] (K : C → X → Y → ℝ)
    (p : C × X → ℝ) (z : C × Y) : ℝ := ∑ i, p (z.1,i) * K z.1 i z.2

theorem kernel_contracts {C X Y : Type*} [Fintype C] [Fintype X] [Fintype Y]
    (K : C → X → Y → ℝ) (pos : ∀ c i j, 0 ≤ K c i j) (mass : ∀ c i, ∑ j, K c i j ≤ 1)
    (p q : C × X → ℝ) : TV (applyKernel K p) (applyKernel K q) ≤ TV p q := by
  unfold TV totalVariation
  simp only [Fintype.sum_prod_type,applyKernel,← Finset.sum_sub_distrib,← sub_mul]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro c _
  calc
    _ ≤ ∑ j, ∑ i, |p (c,i) - q (c,i)| * K c i j := by
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul,abs_of_nonneg (pos _ _ _)])
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (mass c i) (abs_nonneg _)).trans_eq (mul_one _)

variable {V K Y S : Type*} [Fintype V] [Fintype K] [Fintype Y] [DecidableEq Y]
  [Fintype S] [Nonempty S] {n : ℕ}

private def padPerm (σ : Bits n) : Equiv.Perm (Bits n) where
  toFun p := fun i => (p i).xor (σ i)
  invFun p := fun i => (p i).xor (σ i)
  left_inv p := by funext i; change ((p i).xor (σ i)).xor (σ i) = p i; cases p i <;> cases σ i <;> rfl
  right_inv p := by funext i; change ((p i).xor (σ i)).xor (σ i) = p i; cases p i <;> cases σ i <;> rfl

/-- The sender samples sigma independently and publishes the first private
    output XOR sigma. The receiver keeps its preceding view. -/
def masked (p : V × Bits n → ℝ) (z : (V × Bits n) × Bits n) :=
  p (z.1.1,padPerm z.2 z.1.2) / Fintype.card (Bits n)

theorem masked_distance (p q : V × Bits n → ℝ) : TV (masked p) (masked q) = TV p q := by
  unfold TV totalVariation
  simp only [masked, Fintype.sum_prod_type,← sub_div,abs_div,
    abs_of_nonneg (show 0 ≤ (Fintype.card (Bits n) : ℝ) by positivity)]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm]
  have each (σ : Bits n) :
      (∑ pad, |p (v,padPerm σ pad) - q (v,padPerm σ pad)| / Fintype.card (Bits n)) =
      (∑ d, |p (v,d) - q (v,d)|) / Fintype.card (Bits n) := by
    rw [← Finset.sum_div]
    exact congrArg (· / (Fintype.card (Bits n) : ℝ)) (Equiv.sum_comp (padPerm σ) (fun i => |p (v,i)-q (v,i)|))
  simp_rw [each]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

def ideal (view : V → ℝ) (z : V × Bits n) := view z.1 / Fintype.card (Bits n)

/-- The key follows the public mask. The branch decision follows the hash
    image and precedes the independent masking seed. Missing mass is abort. -/
structure Policy (C K Y : Type*) [Fintype K] where
  key : C → K → ℝ
  key_pos : ∀ c k, 0 ≤ key c k
  key_mass : ∀ c, ∑ k, key c k ≤ 1
  keep : C → K → Y → ℝ
  keep_range : ∀ c k y, keep c k y ∈ Set.Icc (0 : ℝ) 1

variable (R : Policy (V × Bits n) K Y) (H : K → Bits n → Y) (h : S → Bits n → Bool)

def packet (b : Bool) (c : V × Bits n) (σ : Bits n) (z : K × Y × S × Bool) :=
  R.key c z.1 * (R.keep c z.1 z.2.1 * packetGiven (H z.1) h b σ z.2)

omit [Fintype V] [Fintype Y] in
private theorem packet_pos (b c σ z) : 0 ≤ packet R H h b c σ z :=
  mul_nonneg (R.key_pos ..) (mul_nonneg (R.keep_range ..).1 (packetGiven_nonneg ..))

omit [Fintype V] in
private theorem packet_mass (b c σ) : ∑ z, packet R H h b c σ z ≤ 1 := by
  rw [Fintype.sum_prod_type]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (R.key_mass c)
  simp only [packet,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left _ (R.key_pos c k)).trans_eq (mul_one _)
  rw [← packetGiven_total (H k) h b σ]
  apply Finset.sum_le_sum
  intro z _
  exact (mul_le_mul_of_nonneg_right (R.keep_range ..).2 (packetGiven_nonneg ..)).trans_eq (one_mul _)

def branch (p : V × Bits n → ℝ) (b : Bool) := applyKernel (packet R H h b) (masked p)

omit [Fintype V] [Fintype Y] in
theorem ideal_branch (view : V → ℝ) (b : Bool) (c : V × Bits n) (k : K) (z : Y × S × Bool) :
    branch R H h (ideal view) b (c,k,z) =
      ideal view c * R.key c k * R.keep c k z.1 * law (H k) h b z := by
  rw [← packetGiven_average]
  unfold branch applyKernel masked ideal packet
  simp only [div_eq_mul_inv, ← Finset.mul_sum, mul_assoc]
  ring

/-- The masked-bit branch retains its original probability even when the
    verifier chooses a key from the first transcript and tests the hash image
    to decide whether to continue. -/
theorem branch_hiding (p : V × Bits n → ℝ) (view : V → ℝ)
    (hv : ∀ v, 0 ≤ view v) (hm : ∑ v, view v ≤ 1) {ε₁ εh : ℝ}
    (first : TV p (ideal view) ≤ ε₁) (herr : 0 ≤ εh)
    (hash : ∀ k, TV (law (H k) h false) (law (H k) h true) ≤ εh) :
    TV (branch R H h p false) (branch R H h p true) ≤ 2*ε₁ + εh := by
  have replace (b : Bool) : TV (branch R H h p b) (branch R H h (ideal view) b) ≤ ε₁ :=
    (kernel_contracts _ (packet_pos R H h b) (packet_mass R H h b) _ _).trans
      ((masked_distance p (ideal view)).le.trans first)
  have pos (c : V × Bits n) : 0 ≤ ideal view c := div_nonneg (hv _) (Nat.cast_nonneg _)
  have ideal_mass : ∑ c : V × Bits n, ideal view c ≤ 1 := by
    have he (v : V) : (Fintype.card (Bits n) : ℝ) * (view v / Fintype.card (Bits n)) = view v := by field_simp
    simpa only [ideal,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,he] using hm
  have core : TV (branch R H h (ideal view) false) (branch R H h (ideal view) true) ≤ εh := by
    unfold TV totalVariation
    rw [Fintype.sum_prod_type,Finset.sum_div]
    calc
      _ ≤ ∑ c, ideal view c * εh := by
        apply Finset.sum_le_sum
        intro c _
        rw [Fintype.sum_prod_type,Finset.sum_div]
        calc
          _ ≤ ∑ k, (ideal view c * R.key c k) * εh := by
            apply Finset.sum_le_sum
            intro k _
            let w := ideal view c * R.key c k
            have hw : 0 ≤ w := mul_nonneg (pos _) (R.key_pos ..)
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (hash k) hw)
            unfold TV totalVariation
            rw [← mul_div_assoc,Finset.mul_sum]
            apply div_le_div_of_nonneg_right _ (by norm_num)
            apply Finset.sum_le_sum
            intro z _
            rw [ideal_branch,ideal_branch,← mul_sub,abs_mul,
              abs_of_nonneg (mul_nonneg hw (R.keep_range ..).1)]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (R.keep_range ..).2 hw).trans_eq (mul_one w)) (abs_nonneg _)
          _ ≤ _ := by
            rw [← Finset.sum_mul,← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (R.key_mass c) (pos c)).trans_eq (mul_one _)) herr
      _ ≤ _ := by rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right ideal_mass herr).trans_eq (one_mul _)
  have reverse : TV (branch R H h (ideal view) true) (branch R H h p true) ≤ ε₁ := by
    simpa only [TV,totalVariation,abs_sub_comm] using replace true
  exact (triangle _ _ _).trans ((add_le_add (replace false)
    ((triangle _ _ _).trans (add_le_add core reverse))).trans_eq (by ring))

private theorem weighted_packet {X Key Out Seed : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Key] [Fintype Out] [DecidableEq Out]
    (f : Key → X → Out) (a : Seed → X → Bool) (key : Key → ℝ) (keep : Key → Out → ℝ)
    (b : Bool) (x : X) : (∑ z : Key × Out × Seed × Bool,
      key z.1 * (keep z.1 z.2.1 * packetGiven (f z.1) a b x z.2)) = ∑ k, key k * keep k (f k x) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  have he (z : Out × Seed × Bool) :
      keep k z.1 * packetGiven (f k) a b x z =
        keep k (f k x) * packetGiven (f k) a b x z := by
    unfold packetGiven
    split
    · rename_i h
      rw [h.1]
    · simp
  simp only [he,← Finset.mul_sum,packetGiven_total,mul_one]

theorem branch_mass (p : V × Bits n → ℝ) (b : Bool) : ∑ z, branch R H h p b z =
    ∑ c, ∑ σ, masked p (c,σ) * ∑ k, R.key c k * R.keep c k (H k σ) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  unfold branch applyKernel
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only
  rw [← Finset.mul_sum]
  exact congrArg (masked p (c,σ) * ·) (weighted_packet H h (R.key c) (R.keep c) b σ)

theorem tested_le {Z : Type*} [Fintype Z] (p q : Z → ℝ) (mass : ∑ z, p z = ∑ z, q z)
    (test : Z → ℝ) (bounded : ∀ z, test z ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ z, p z * test z) - (∑ z, q z * test z)| ≤ totalVariation p q := by
  have h (z : Z) : |2*test z-1| ≤ 1 := abs_le.mpr ⟨by linarith [(bounded z).1], by linarith [(bounded z).2]⟩
  have zero : (∑ z, (p z - q z)) = 0 := by rw [Finset.sum_sub_distrib,mass,sub_self]
  have eq : 2*((∑ z, p z * test z) - (∑ z, q z * test z)) =
      ∑ z, (p z-q z)*(2*test z-1) := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    rw [← add_zero (∑ z, (p z-q z)*(2*test z-1)),← zero,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have H := (Finset.abs_sum_le_sum_abs (fun z => (p z-q z)*(2*test z-1)) Finset.univ).trans
    (Finset.sum_le_sum fun z _ => (abs_mul _ _).le.trans
      ((mul_le_mul_of_nonneg_left (h z) (abs_nonneg _)).trans_eq (mul_one _)))
  rw [← eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  unfold totalVariation
  linarith

theorem branch_score (p : V × Bits n → ℝ) (view : V → ℝ)
    (hv : ∀ v, 0 ≤ view v) (hm : ∑ v, view v ≤ 1) {ε₁ εh : ℝ}
    (first : totalVariation p (ideal view) ≤ ε₁) (herr : 0 ≤ εh)
    (hash : ∀ k, totalVariation (law (H k) h false) (law (H k) h true) ≤ εh)
    (test : ((V × Bits n) × (K × Y × S × Bool)) → ℝ) (bounded : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    |(∑ z, branch R H h p false z * test z) - (∑ z, branch R H h p true z * test z)| ≤ 2*ε₁+εh :=
  (tested_le _ _ ((branch_mass R H h p false).trans (branch_mass R H h p true).symm) test bounded).trans
    (branch_hiding R H h p view hv hm first herr hash)

theorem affine_branch_score {output gap : ℕ} (width : n = output + gap)
    (receiver : Policy (V × Bits n) K (Bits output)) (hash : K → Bits n → Bits output)
    (p : V × Bits n → ℝ) (view : V → ℝ) (hv : ∀ v, 0 ≤ view v) (hm : ∑ v, view v ≤ 1)
    {ε : ℝ} (first : totalVariation p (ideal view) ≤ ε)
    (test : ((V × Bits n) × K × Bits output × (Bits n × Bool) × Bool) → ℝ)
    (bounded : ∀ z, test z ∈ Set.Icc (0:ℝ) 1) :
    |(∑ z, branch receiver hash affineMask p false z * test z) -
      (∑ z, branch receiver hash affineMask p true z * test z)| ≤
      2*ε + Real.exp (-(Real.log 2 / 2)*gap) :=
  branch_score receiver hash affineMask p view hv hm first (Real.exp_pos _).le
    (fun k => totalVariation_affineMask_le width (hash k)) test bounded

end
end OwfCommit.AdaptiveMask
