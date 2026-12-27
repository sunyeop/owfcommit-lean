import OwfCommit.Model.PostQuantumOWF

/-! Real weights of the coherent Hadamard tests used for the two CHV
matrix functions. The sign convention assigns (+1) to the zero wire. -/
namespace OwfCommit.RowSynthesisMoments
noncomputable section

def phase (b : Bool) : ℝ := if b then -1 else 1

def prob (x : ℝ) (b : Bool) : ℝ := (1 + phase b * x)/2

def weight (x : ℝ) : (n : ℕ) → Bits n → ℝ
  | 0, _ => 1
  | n+1, h => prob x (h 0) * weight x n (Fin.tail h)

def zeros {n : ℕ} (h : Bits n) := (List.ofFn h).count false

def tally {n : ℕ} (h : Bits n) : ℝ := 2 * (zeros h : ℝ) - n

def average {n : ℕ} (h : Bits n) : ℝ := tally h / n

def response {n : ℕ} (mark : Bits n → ℝ) (x : ℝ) : ℝ :=
  ∑ h, weight x n h * mark h

variable {n : ℕ} {x : ℝ}

theorem tally_cons (b : Bool) (h : Bits n) :
    tally (Fin.cons b h) = phase b + tally h := by
  cases b <;> simp [tally,phase,zeros,List.ofFn_succ] <;> ring

theorem zeros_le (h : Bits n) : zeros h ≤ n := by
  simpa [zeros] using List.count_le_length (a := false) (l := List.ofFn h)

theorem average_mem (hn : 0 < n) (h : Bits n) : average h ∈ Set.Icc (-1) 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have lo : (0:ℝ) ≤ zeros h := by positivity
  have hi : (zeros h : ℝ) ≤ n := by exact_mod_cast zeros_le h
  unfold average tally
  exact ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

theorem weight_nonneg (hx : x ∈ Set.Icc (-1) 1) (h : Bits n) : 0 ≤ weight x n h := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    refine mul_nonneg ?_ (ih _)
    cases h 0 <;> simp [prob,phase] <;> linarith [hx.1,hx.2]

theorem sum_cons {M : Type*} [AddCommMonoid M] (f : Bits (n+1) → M) :
    ∑ h, f h = ∑ h : Bits n, ∑ b : Bool, f (Fin.cons b h) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem weight_sum (x : ℝ) (n : ℕ) : ∑ h, weight x n h = 1 := by
  induction n with
  | zero => simp [weight,Bits]
  | succ n ih =>
    rw [sum_cons]
    refine Eq.trans (Finset.sum_congr rfl ?_) ih
    intro h _
    simp only [Fintype.sum_bool,weight,Fin.cons_zero,Fin.tail_cons,prob,phase,
      Bool.false_eq_true,ite_false,ite_true]
    ring

theorem variance (x : ℝ) (n : ℕ) :
    ∑ h : Bits n, weight x n h * (tally h - n*x)^2 = n*(1-x^2) := by
  induction n with
  | zero => simp [tally,zeros,weight,Bits]
  | succ n ih =>
    rw [sum_cons]
    calc
      _ = ∑ h : Bits n, (weight x n h * (tally h - n*x)^2 + weight x n h * (1-x^2)) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [Fintype.sum_bool,tally_cons,tally_cons]
        simp only [weight,Fin.cons_zero,Fin.tail_cons,Nat.cast_succ,prob,phase,
          Bool.false_eq_true,ite_false,ite_true]
        ring
      _ = _ := by rw [Finset.sum_add_distrib,ih,← Finset.sum_mul,weight_sum,Nat.cast_succ]; ring

theorem mse (x : ℝ) (hn : 0 < n) :
    ∑ h : Bits n, weight x n h * (average h - x)^2 ≤ (n : ℝ)⁻¹ := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have eq (h : Bits n) : average h - x = (tally h - n*x)/n := by
    unfold average
    field_simp
  simp_rw [eq,div_pow,← mul_div_assoc]
  rw [← Finset.sum_div,variance]
  field_simp
  nlinarith [sq_nonneg x]

theorem response_congr (x : ℝ) (mark : Bits n → ℝ) (target : ℝ) :
    response mark x - target = ∑ h, weight x n h * (mark h - target) := by
  rw [response]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,weight_sum,one_mul]

theorem response_sq (hx : x ∈ Set.Icc (-1) 1) (mark : Bits n → ℝ) (target : ℝ) :
    (response mark x - target)^2 ≤ ∑ h, weight x n h * (mark h - target)^2 := by
  let m := response mark x - target
  have pos : 0 ≤ ∑ h, weight x n h * ((mark h - target) - m)^2 :=
    Finset.sum_nonneg fun h _ => mul_nonneg (weight_nonneg hx h) (sq_nonneg _)
  have split (h : Bits n) :
      weight x n h * ((mark h - target) - m)^2 =
        weight x n h * (mark h - target)^2 - 2*m*(weight x n h*(mark h - target)) +
          weight x n h * m^2 := by ring
  simp_rw [split] at pos
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← response_congr,
    ← Finset.sum_mul, weight_sum] at pos
  change m^2 ≤ _
  change 0 ≤ _ - 2*m*m + 1*m^2 at pos
  linarith

end
end OwfCommit.RowSynthesisMoments
