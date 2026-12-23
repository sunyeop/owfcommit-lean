import V19TriangularPairs

/-! First-moment bound for fixed sets under the native triangular receiver law. -/
namespace OwfCommit.V19TriangularMean

open ClassicalInteraction InteractiveHashing NativeIHSource V19CausalIH
open scoped Classical ENNReal
noncomputable section

/-- Uniform real mean on a finite set of receiver choices. -/
def average {X : Type} [Fintype X] (value : X → ℝ) : ℝ :=
  (∑ x, value x) / Fintype.card X

theorem average_le {X : Type} [Fintype X] {f g : X → ℝ} (le : ∀ x, f x ≤ g x) :
    average f ≤ average g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => le x) (Nat.cast_nonneg _)

theorem average_nonneg {X : Type} [Fintype X] {f : X → ℝ} (nonneg : ∀ x, 0 ≤ f x) :
    0 ≤ average f :=
  div_nonneg (Finset.sum_nonneg fun x _ => nonneg x) (Nat.cast_nonneg _)

@[simp] theorem average_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) :
    average (fun _ : X => c) = c := by
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  simp only [average,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

private theorem average_add {X : Type} [Fintype X] (f g : X → ℝ) :
    average (fun x => f x + g x) = average f + average g := by
  rw [average,Finset.sum_add_distrib,add_div]
  rfl

private theorem average_mul {X : Type} [Fintype X] (c : ℝ) (f : X → ℝ) :
    average (fun x => c * f x) = c * average f := by
  rw [average,← Finset.mul_sum, mul_div_assoc]
  rfl

private theorem average_div {X : Type} [Fintype X] (c : ℝ) (f : X → ℝ) :
    average (fun x => f x / c) = average f / c := by
  simp only [average,div_eq_mul_inv,← Finset.sum_mul]
  ring

private theorem average_sum {X Y : Type} [Fintype X] (s : Finset Y) (f : X → Y → ℝ) :
    average (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, average (fun x => f x y) := by
  simp only [average,← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem average_sq {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) :
    (average f)^2 ≤ average (fun x => (f x)^2) := by
  have nonneg := average_nonneg (f := fun x => (f x-average f)^2) (fun x => sq_nonneg _)
  have expanded : (fun x => (f x-average f)^2) =
      fun x => (f x)^2 + (-2*average f)*f x + (average f)^2 := by
    funext x
    ring
  rw [expanded,average_add,average_add,average_mul,average_const] at nonneg
  nlinarith

private theorem average_sqrt_le {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ)
    (nonneg : ∀ x, 0 ≤ f x) :
    average (fun x => Real.sqrt (f x)) ≤ Real.sqrt (average f) := by
  have h := average_sq (fun x => Real.sqrt (f x))
  simp_rw [Real.sq_sqrt (nonneg _)] at h
  exact (Real.le_sqrt (average_nonneg fun _ => Real.sqrt_nonneg _) (average_nonneg nonneg)).mpr h

theorem uniform_average {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ)
    (nonneg : ∀ x, 0 ≤ f x) :
    expect (PMF.uniformOfFintype X) (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (average f) := by
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [expect,tsum_fintype,average,div_eq_inv_mul,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro x _
    rw [PMF.uniformOfFintype_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos pos,
      ENNReal.ofReal_mul (inv_nonneg.mpr pos.le)]
  · exact fun x _ => mul_nonneg (inv_nonneg.mpr pos.le) (nonneg x)

/-- Peel off the pivot. Back-substitution determines its unique bit for
each suffix compatible with the just-issued reply. -/
def next {n : ℕ} (Γ : Finset (Bits (n+1))) (row : Bits n) (b : Bool) : Finset (Bits n) :=
  Finset.univ.filter fun x => cons (xor b (innerProduct row x)) x ∈ Γ

private theorem next_count {n : ℕ} (Γ : Finset (Bits (n+1))) (row : Bits n) (b : Bool) :
    (next Γ row b).card = (Γ.filter fun x => xor (x 0) (innerProduct row (Fin.tail x)) = b).card := by
  let liftWord (x : Bits n) := cons (xor b (innerProduct row x)) x
  have inj : Function.Injective liftWord := by
    intro x y eq
    simpa [liftWord] using congrArg Fin.tail eq
  have both : (next Γ row b).image liftWord =
      Γ.filter (fun x => xor (x 0) (innerProduct row (Fin.tail x)) = b) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,next,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨hy,?_⟩
      have cancel (a c : Bool) : xor (xor a c) c = a := by cases a <;> cases c <;> rfl
      simp [liftWord,cancel]
    · rintro ⟨inΓ,reply⟩
      have first (a c v : Bool) (h : xor a c = v) : xor v c = a := by
        subst v
        cases a <;> cases c <;> rfl
      have lifted : liftWord (Fin.tail x) = x := by
        unfold liftWord
        rw [first _ _ _ reply]
        exact Fin.cons_self_tail x
      exact ⟨Fin.tail x,lifted ▸ inΓ,lifted⟩
  rw [← both,Finset.card_image_of_injective _ inj]

theorem count_next {m k : ℕ} (Γ : Finset (Bits (k+(m+1)))) (row : Bits (k+m)) (b : Bool)
    (τ : PublicTranscript m k) :
    compatibleCount Γ (((row,b),τ) : PublicTranscript (m+1) k) = compatibleCount (next Γ row b) τ := by
  unfold compatibleCount
  apply congrArg Finset.card
  apply Finset.ext
  intro z
  rw [Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change cons (xor b (innerProduct row (lookup τ z))) (lookup τ z) ∈ Γ ↔ lookup τ z ∈ next Γ row b
  simp only [next,Finset.mem_filter,Finset.mem_univ,true_and]

private def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] private theorem sign_sq (b : Bool) : (sign b)^2 = 1 := by cases b <;> norm_num [sign]

private def parity {n : ℕ} (row : Bits n) (x : Bits (n+1)) : Bool :=
  xor (x 0) (innerProduct row (Fin.tail x))

private def imbalance {n : ℕ} (Γ : Finset (Bits (n+1))) (row : Bits n) : ℝ :=
  ∑ x ∈ Γ, sign (parity row x)

private theorem twice_next {n : ℕ} (Γ : Finset (Bits (n+1))) (row : Bits n) (b : Bool) :
    2 * ((next Γ row b).card : ℝ) = Γ.card + sign b * imbalance Γ row := by
  rw [next_count]
  simp only [imbalance,Finset.card_eq_sum_ones, Nat.cast_sum,Nat.cast_one,
    ← Finset.sum_add_distrib,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  change 2 * (if parity row x = b then (1 : ℝ) else 0) = 1 + sign b * sign (parity row x)
  cases parity row x <;> cases b <;> norm_num [sign]

/-- The contribution of equal tails and opposite first bits is negative.
For distinct tails the uniform suffix cancels the cross term. -/
private theorem sign_pair_average {n : ℕ} (x y : Bits (n+1)) :
    average (fun row => sign (parity row x) * sign (parity row y)) ≤ if x = y then 1 else 0 := by
    by_cases eq : x = y
    · subst y
      simp [← pow_two]
    · let agrees := V19TriangularPairs.rowAgrees x y
      let ind (row : Bits n) : ℝ := if agrees row then 1 else 0
      have ind_nn (row : Bits n) : 0 ≤ ind row := by unfold ind; split <;> norm_num
      have castInd (row : Bits n) : ENNReal.ofReal (ind row) = if agrees row then 1 else 0 := by
        cases h : agrees row <;> simp [ind,h]
      have avg := uniform_average ind ind_nn
      simp_rw [castInd] at avg
      rw [expect_indicator,V19TriangularPairs.row_agree_mass eq] at avg
      have h : ENNReal.ofReal (average ind) ≤ (2 : ℝ≥0∞)⁻¹ := by
        rw [← avg]
        split <;> simp
      have half : average ind ≤ 1/2 := by
        apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/2)).mp
        rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num)]
        simpa using h
      have score (row : Bits n) : sign (parity row x) * sign (parity row y) = 2*ind row + (-1) := by
        unfold ind agrees V19TriangularPairs.rowAgrees
        simp only [innerProduct,Fin.cons_zero,Fin.tail_cons,Bool.true_and]
        change sign (parity row x) * sign (parity row y) =
          2 * (if parity row x == parity row y then (1 : ℝ) else 0) + (-1)
        cases parity row x <;> cases parity row y <;> norm_num [sign]
      simp_rw [score,average_add,average_mul,average_const,ite_eq_right eq]
      linarith

private theorem energy {n : ℕ} (Γ : Finset (Bits (n+1))) :
    average (fun row => imbalance Γ row ^ 2) ≤ Γ.card := by
  let term (row : Bits n) (x y : Bits (n+1)) := sign (parity row x) * sign (parity row y)
  have expanded (row : Bits n) : imbalance Γ row ^ 2 = ∑ x ∈ Γ, ∑ y ∈ Γ, term row x y := by
    rw [imbalance,pow_two,Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.mul_sum ..
  calc
    _ = average (fun row => ∑ x ∈ Γ, ∑ y ∈ Γ, term row x y) := congrArg average (funext expanded)
    _ = ∑ x ∈ Γ, ∑ y ∈ Γ, average (fun row => term row x y) := by
      rw [average_sum]
      exact Finset.sum_congr rfl fun x _ => average_sum Γ _
    _ ≤ ∑ x ∈ Γ, ∑ y ∈ Γ, (if x = y then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => sign_pair_average x y
    _ = Γ.card := by
      conv_rhs => rw [Finset.card_eq_sum_ones,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_eq_single_of_mem x hx (fun y _ ne => ite_eq_right (Ne.symm ne))]
      simp

/-- Even with an answer chosen from the sampled suffix, the conditional
expectation of the surviving list has this one-pivot bound. -/
theorem one_step {n : ℕ} (Γ : Finset (Bits (n+1))) (answer : Bits n → Bool) :
    average (fun row => ((next Γ row (answer row)).card : ℝ)) ≤ (Γ.card + Real.sqrt Γ.card)/2 := by
  have absBound : average (fun row => |imbalance Γ row|) ≤ Real.sqrt Γ.card := by
    have h := average_sqrt_le (fun row => imbalance Γ row ^ 2) (fun _ => sq_nonneg _)
    simp only [Real.sqrt_sq_eq_abs] at h
    exact h.trans (Real.sqrt_le_sqrt (energy Γ))
  have point (row : Bits n) : ((next Γ row (answer row)).card : ℝ) ≤ (Γ.card + |imbalance Γ row|)/2 := by
    have h := twice_next Γ row (answer row)
    have le : sign (answer row) * imbalance Γ row ≤ |imbalance Γ row| := by
      cases answer row
      · simpa [sign] using le_abs_self (imbalance Γ row)
      · simpa [sign] using neg_le_abs (imbalance Γ row)
    linarith
  refine (average_le point).trans ?_
  rw [average_div,average_add,average_const]
  linarith

/-- Expected surviving list size against the given deterministic strategy. -/
def trialMean : {m k : ℕ} → Finset (Bits (k+m)) → Strategy m k → ℝ
  | 0, _, Γ, _ => Γ.card
  | _+1, _, Γ, a => average fun row => trialMean (next Γ row (a row).1) (a row).2

theorem trialMean_nonneg {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    0 ≤ trialMean Γ a := by
  induction m with
  | zero => exact Nat.cast_nonneg _
  | succ m ih => exact average_nonneg fun row => ih _ _

theorem trialMean_eq {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    expect a.law (meanReward Γ) = ENNReal.ofReal (trialMean Γ a) := by
  induction m with
  | zero =>
    rw [Strategy.law,uniformRows,expect_map]
    erw [expect_pure]
    simp [meanReward,compatibleCount,lookup,trialMean]
    apply congrArg Finset.card
    apply Finset.ext
    intro z
    change z ∈ (Finset.univ.filter (fun y : Bits k => y ∈ Γ)) ↔ z ∈ Γ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  | succ m ih =>
    rw [Strategy.law,expect_map,uniformRows,expect_bind]
    have tails : (fun row : Bits (k+m) => expect ((uniformRows k m).map (row, ·))
        (fun rows => meanReward Γ (a.transcript rows))) =
        fun row => expect (a row).2.law (meanReward (next Γ row (a row).1)) := by
      funext row
      rw [Strategy.law,expect_map,expect_map]
      congr 1
      funext later
      unfold meanReward
      exact_mod_cast count_next Γ row (a row).1 ((a row).2.transcript later)
    erw [tails]
    simp_rw [ih]
    exact uniform_average _ (fun _ => trialMean_nonneg _ _)

private abbrev q : ℝ := Real.sqrt 2
private def bonus (m : ℕ) : ℝ := 3*(q^m-1)

/-- Size bound with `m` pivots still to run. -/
def potential (m : ℕ) (v : ℝ) : ℝ := (Real.sqrt v+bonus m)^2 / (2 : ℝ)^m

theorem potential_zero {v : ℝ} (hv : 0 ≤ v) : potential 0 v = v := by
  simp [potential,bonus,Real.sq_sqrt hv]

theorem potential_nonneg (m : ℕ) (v : ℝ) : 0 ≤ potential m v := by
  unfold potential
  positivity

private theorem q_sq : q^2 = 2 := Real.sq_sqrt (by norm_num)

private theorem q_lower : (4/3 : ℝ) ≤ q :=
  (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)

private theorem bonus_nonneg (m : ℕ) : 0 ≤ bonus m := by
  have hq : (1 : ℝ) ≤ q := by linarith [q_lower]
  unfold bonus
  have h := one_le_pow₀ hq (n := m)
  linarith

theorem average_potential_le {X : Type} [Fintype X] [Nonempty X]
    (m : ℕ) (f : X → ℝ) (nonneg : ∀ x, 0 ≤ f x) :
    average (fun x => potential m (f x)) ≤ potential m (average f) := by
  have expand (v : ℝ) (hv : 0 ≤ v) : potential m v =
      (v + (2*bonus m)*Real.sqrt v + (bonus m)^2)/(2 : ℝ)^m := by
    unfold potential
    congr 1
    nlinarith [Real.sq_sqrt hv]
  simp_rw [expand _ (nonneg _),average_div,average_add,average_mul,average_const]
  rw [expand _ (average_nonneg nonneg)]
  have h := mul_le_mul_of_nonneg_left (average_sqrt_le f nonneg)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (bonus_nonneg m))
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem potential_step (m : ℕ) {u v : ℝ} (hu : 0 ≤ u)
    (hv : v ≤ (u+Real.sqrt u)/2) : potential m v ≤ potential (m+1) u := by
  have qpos : 0 < q := by linarith [q_lower]
  have rhs : 0 ≤ (Real.sqrt u + 1)/q := by positivity
  have root : Real.sqrt v ≤ (Real.sqrt u + 1)/q := by
    have sq : v ≤ ((Real.sqrt u+1)/q)^2 := by
      rw [div_pow,q_sq]
      exact hv.trans (by nlinarith [Real.sq_sqrt hu,Real.sqrt_nonneg u])
    exact (Real.sqrt_le_sqrt sq).trans_eq (Real.sqrt_sq rhs)
  have hleft : q*Real.sqrt v ≤ Real.sqrt u+1 := by
    linarith [(le_div_iff₀ qpos).mp root]
  have scale : q*(Real.sqrt v+bonus m) ≤ Real.sqrt u+bonus (m+1) := by
    unfold bonus
    rw [pow_succ]
    nlinarith [q_lower]
  unfold potential
  calc
    _ = (q*(Real.sqrt v+bonus m))^2/(2 : ℝ)^(m+1) := by
      rw [mul_pow,q_sq,pow_succ]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (mul_nonneg qpos.le (add_nonneg (Real.sqrt_nonneg _) (bonus_nonneg m))) scale _

theorem trialMean_le {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    trialMean Γ a ≤ potential m Γ.card := by
  induction m with
  | zero => exact (potential_zero (Nat.cast_nonneg Γ.card)).ge
  | succ m ih =>
    change average (fun row => trialMean (next Γ row (a row).1) (a row).2) ≤ _
    refine (average_le fun row => ih (next Γ row (a row).1) (a row).2).trans ?_
    exact (average_potential_le m _ (fun _ => Nat.cast_nonneg _)).trans
      (potential_step m (Nat.cast_nonneg _) (one_step Γ (fun row => (a row).1)))

theorem potential_upper (m : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    potential m v ≤ 18 + 2*v/(2 : ℝ)^m := by
  have square : (q^m)^2 = (2 : ℝ)^m := by rw [← pow_mul,pow_mul',q_sq]
  have sqBound : (Real.sqrt v + bonus m)^2 ≤ 2*v + 18*(2 : ℝ)^m := by
    have hbonus : bonus m ≤ 3*q^m := by unfold bonus; linarith
    apply (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (bonus_nonneg m)) (add_le_add_right hbonus _) 2).trans
    nlinarith [sq_nonneg (Real.sqrt v-3*q^m),Real.sq_sqrt hv]
  unfold potential
  have dpos : (0 : ℝ) < 2^m := by positivity
  apply (div_le_iff₀ dpos).mpr
  rw [add_mul,div_mul_cancel₀ _ dpos.ne']
  linarith only [sqBound]

theorem potential_bound (m : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    potential m v ≤ 24 + 2*v/(2 : ℝ)^m := by
  linarith only [potential_upper m hv]

/-- The first field of `ClassicalFixedSet` holds for the actual triangular
receiver. -/
theorem mean {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    expect a.law (meanReward Γ) ≤ hnorvMean Γ := by
  rw [trialMean_eq,hnorvMean]
  apply ENNReal.ofReal_le_ofReal
  refine ((trialMean_le Γ a).trans (potential_bound m _ (Nat.cast_nonneg Γ.card))).trans_eq ?_
  have scale : (2 : ℝ)^(k+1) * ((Γ.card : ℝ)/2^(k+m)) = 2*Γ.card/2^m := by
    rw [pow_succ,pow_add]
    field_simp
  rw [labelDensity,scale]

end
end OwfCommit.V19TriangularMean
