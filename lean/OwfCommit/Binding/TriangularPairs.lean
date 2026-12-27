import OwfCommit.Binding.CausalIH

/-! Fixed-label compatibility under the native independent triangular row
sampler. A random suffix either separates two fixed labels with a fair bit,
or the pivot itself separates them. -/
namespace OwfCommit.TriangularPairs

open InteractiveHashing NativeIHSource CausalIH
open scoped Classical ENNReal
noncomputable section

/-- The difference of two responses to the same random suffix. -/
def rowDifference {n : ℕ} (x y row : Bits n) : Bool :=
  xor (innerProduct row x) (innerProduct row y)

private theorem combine : ∀ (b x y a c : Bool), xor (xor (b && x) a) (xor (b && y) c) =
    xor (b && xor x y) (xor a c) := by decide

private theorem rowDifference_cons {n : ℕ} (x y : Bits (n+1)) (b : Bool) (row : Bits n) :
    rowDifference x y (Fin.cons b row) =
      xor (b && xor (x 0) (y 0)) (rowDifference (Fin.tail x) (Fin.tail y) row) := by
  simp only [rowDifference,innerProduct,Fin.cons_zero,Fin.tail_cons,combine]

private def shift (a : Bool) : Bool ≃ Bool where
  toFun b := xor a b
  invFun b := xor a b
  left_inv b := by cases a <;> cases b <;> rfl
  right_inv b := by cases a <;> cases b <;> rfl

private theorem uniform_shift (a : Bool) :
    (PMF.uniformOfFintype Bool).map (fun b => xor a b) = PMF.uniformOfFintype Bool :=
  PermutationDecoder.map_uniform (shift a)

private theorem split_uniform (n : ℕ) : PMF.uniformOfFintype (Bits (n+1)) =
    (PMF.uniformOfFintype Bool).bind fun b => (PMF.uniformOfFintype (Bits n)).map (Fin.cons b) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← PermutationDecoder.map_uniform e,NativeTape.Reader.uniform_pair,PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- Uniform suffix rows give an exactly fair response difference for any
two distinct fixed suffix labels. -/
theorem row_difference_law {n : ℕ} {x y : Bits n} (different : x ≠ y) :
    (PMF.uniformOfFintype (Bits n)).map (rowDifference x y) = PMF.uniformOfFintype Bool := by
  induction n with
  | zero => exact (different (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [split_uniform,PMF.map_bind]
    simp only [PMF.map_comp,Function.comp_def,rowDifference_cons]
    by_cases tail : Fin.tail x = Fin.tail y
    · have heads : x 0 ≠ y 0 := by
        intro h
        apply different
        rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,h,tail]
      have headDiff : xor (x 0) (y 0) = true := by
        cases hx : x 0 <;> cases hy : y 0 <;> simp_all
      have same (b : Bool) (row : Bits n) :
          xor (b && xor (x 0) (y 0)) (rowDifference (Fin.tail x) (Fin.tail y) row) = b := by
        simp [headDiff,tail,rowDifference]
      simp only [same]
      change (PMF.uniformOfFintype Bool).bind
        (fun b => (PMF.uniformOfFintype (Bits n)).map (Function.const _ b)) = _
      simp only [PMF.map_const,PMF.bind_pure]
    · have law (b : Bool) :
          (PMF.uniformOfFintype (Bits n)).map (fun row =>
            xor (b && xor (x 0) (y 0)) (rowDifference (Fin.tail x) (Fin.tail y) row)) =
            PMF.uniformOfFintype Bool := by
        rw [show (fun row => xor (b && xor (x 0) (y 0)) (rowDifference (Fin.tail x) (Fin.tail y) row)) =
          (fun h => xor (b && xor (x 0) (y 0)) h) ∘ rowDifference (Fin.tail x) (Fin.tail y) from rfl,
          ← PMF.map_comp,ih tail,uniform_shift]
      simp only [law,PMF.bind_const]

/-- Whether the two labels give the same response at the current pivot. -/
def rowAgrees {n : ℕ} (x y : Bits (n+1)) (row : Bits n) : Bool :=
  innerProduct (Fin.cons true row) x == innerProduct (Fin.cons true row) y

private theorem agrees_eq {n : ℕ} (x y : Bits (n+1)) (row : Bits n) :
    rowAgrees x y row = (rowDifference (Fin.tail x) (Fin.tail y) row == xor (x 0) (y 0)) := by
  simp only [rowAgrees,innerProduct,Fin.cons_zero,Fin.tail_cons,Bool.true_and,rowDifference]
  cases x 0 <;> cases y 0 <;> cases innerProduct row (Fin.tail x) <;> cases innerProduct row (Fin.tail y) <;> rfl

private theorem uniform_eq_mass (b : Bool) :
    ((PMF.uniformOfFintype Bool).map (fun a => a == b)) true = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply,tsum_eq_single b]
  · simp [PMF.uniformOfFintype_apply]
  · intro c other
    simp [other]

theorem row_agree_mass {n : ℕ} {x y : Bits (n+1)} (different : x ≠ y) :
    ((PMF.uniformOfFintype (Bits n)).map (rowAgrees x y)) true =
      if Fin.tail x = Fin.tail y then 0 else (2 : ℝ≥0∞)⁻¹ := by
  have rewrite : rowAgrees x y = (fun d => d == xor (x 0) (y 0)) ∘ rowDifference (Fin.tail x) (Fin.tail y) :=
    funext (agrees_eq x y)
  by_cases tail : Fin.tail x = Fin.tail y
  · have heads : x 0 ≠ y 0 := by
      intro h
      apply different
      rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,h,tail]
    have headDiff : xor (x 0) (y 0) = true := by
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all
    have constant : rowAgrees x y = Function.const _ false := by
      funext row
      simp [agrees_eq,tail,headDiff,rowDifference]
    rw [constant,PMF.map_const,ite_eq_left tail]
    simp [PMF.pure_apply]
  · rw [rewrite,← PMF.map_comp,row_difference_law tail,ite_eq_right tail,uniform_eq_mass]

/-- The same two fixed labels give identical honest response vectors on the
chosen row tape. Any transcript compatible with both must pass this test. -/
def transcriptsAgree {m k : ℕ} (x y : Bits (k+m)) (rows : Rows m k) : Bool :=
  decide (honestTranscript rows x = honestTranscript rows y)

private theorem agrees_step {m k : ℕ} (x y : Bits (k+(m+1))) (row : Bits (k+m)) (rest : Rows m k) :
    transcriptsAgree x y (show Rows (m+1) k from (row,rest)) =
      (rowAgrees x y row && transcriptsAgree (Fin.tail x) (Fin.tail y) rest) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowAgrees,transcriptsAgree,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  change (((row, innerProduct (Fin.cons true row) x), honestTranscript rest (Fin.tail x)) =
    ((row, innerProduct (Fin.cons true row) y), honestTranscript rest (Fin.tail y))) ↔ _
  simp only [Prod.mk.injEq,true_and]

def agreeMass {m k : ℕ} (x y : Bits (k+m)) : ℝ≥0∞ :=
  ((uniformRows k m).map (transcriptsAgree x y)) true

private theorem agreeMass_step {m k : ℕ} (x y : Bits (k+(m+1))) :
    agreeMass (m := m+1) (k := k) x y =
      ((PMF.uniformOfFintype (Bits (k+m))).map (rowAgrees x y)) true *
        agreeMass (m := m) (k := k) (Fin.tail x) (Fin.tail y) := by
  change ((uniformRows k (m+1)).map (transcriptsAgree x y)) true = _
  rw [← expect_indicator]
  change expect ((PMF.uniformOfFintype (Bits (k+m))).bind fun row =>
    (uniformRows k m).map (fun rest => (show Rows (m+1) k from (row,rest)))) _ = _
  rw [expect_bind]
  have splitRow (row : Bits (k+m)) :
      expect ((uniformRows k m).map (fun rest => (show Rows (m+1) k from (row,rest))))
        (fun out => if transcriptsAgree x y out then 1 else 0) =
      expect (uniformRows k m) (fun rest => if rowAgrees x y row &&
          transcriptsAgree (Fin.tail x) (Fin.tail y) rest then 1 else 0) := by
    rw [expect_map]
    simp only [agrees_step]
  simp_rw [splitRow]
  have factor (row : Bits (k+m)) :
      expect (uniformRows k m) (fun rest => if rowAgrees x y row &&
          transcriptsAgree (Fin.tail x) (Fin.tail y) rest then 1 else 0) =
        (if rowAgrees x y row then 1 else 0) * agreeMass (m := m) (k := k) (Fin.tail x) (Fin.tail y) := by
    cases rowAgrees x y row
    · simp
    · simp only [Bool.true_and,ite_true,one_mul,agreeMass,expect_indicator]
  simp_rw [factor]
  change (∑' row, PMF.uniformOfFintype (Bits (k+m)) row *
    ((if rowAgrees x y row then 1 else 0) * agreeMass (m := m) (k := k) (Fin.tail x) (Fin.tail y))) = _
  simp_rw [← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  exact congrArg (· * agreeMass (m := m) (k := k) (Fin.tail x) (Fin.tail y))
    (expect_indicator (PMF.uniformOfFintype (Bits (k+m))) (rowAgrees x y))

/-- Two distinct fixed full labels agree on all native triangular
challenges with probability at most `2⁻ᵐ`. -/
theorem fixed_pair {m k : ℕ} {x y : Bits (k+m)} (different : x ≠ y) :
    agreeMass (m := m) (k := k) x y ≤ ((2 : ℝ≥0∞)⁻¹)^m := by
  induction m with
  | zero => simpa only [agreeMass,pow_zero] using PMF.coe_le_one _ true
  | succ m ih =>
    have row : ((PMF.uniformOfFintype (Bits (k+m))).map (rowAgrees x y)) true =
        if Fin.tail x = Fin.tail y then 0 else (2 : ℝ≥0∞)⁻¹ := row_agree_mass (n := k+m) different
    rw [agreeMass_step,row]
    by_cases tail : Fin.tail x = Fin.tail y
    · simp [tail]
    · rw [ite_eq_right tail,pow_succ']
      exact mul_le_mul_of_nonneg_left (ih tail) zero_le

/-- Public compatibility is membership in the original lookup fiber. -/
def compatible {m k : ℕ} (τ : PublicTranscript m k) (x : Bits (k+m)) : Prop :=
  honestTranscript (challenges τ) x = τ

theorem compatible_iff_lookup {m k : ℕ} (τ : PublicTranscript m k) (x : Bits (k+m)) :
    compatible τ x ↔ ∃ z : Bits k, lookup τ z = x := by
  constructor
  · intro h
    refine ⟨privateIndex x,?_⟩
    have eq := lookup_honest (challenges τ) x
    rwa [show honestTranscript (challenges τ) x = τ from h] at eq
  · rintro ⟨z,rfl⟩
    exact honest_lookup τ z

def pairReward {m k : ℕ} (x y : Bits (k+m)) (τ : PublicTranscript m k) : ℝ≥0∞ :=
  if compatible τ x ∧ compatible τ y then 1 else 0

private theorem strategy_challenges {m k : ℕ} (a : Strategy m k) (rows : Rows m k) :
    challenges (a.transcript rows) = rows := by
  induction m with
  | zero => cases rows; rfl
  | succ m ih =>
    obtain ⟨row,tail⟩ := rows
    change (row,challenges ((a row).2.transcript tail)) = (row,tail)
    rw [ih]

/-- Even when each reply depends on the preceding rows, both fixed labels
can be compatible only on the same event in the original row sampler. -/
theorem strategy_pair {m k : ℕ} (a : Strategy m k) {x y : Bits (k+m)} (different : x ≠ y) :
    expect a.law (pairReward x y) ≤ ((2 : ℝ≥0∞)⁻¹)^m := by
  rw [Strategy.law,expect_map]
  calc
    _ ≤ expect (uniformRows k m) (fun rows => if transcriptsAgree x y rows then 1 else 0) := by
      apply expect_mono
      intro rows
      by_cases both : compatible (a.transcript rows) x ∧ compatible (a.transcript rows) y
      · obtain ⟨left,right⟩ := both
        have agree : transcriptsAgree x y rows = true := by
          apply decide_eq_true
          rw [← strategy_challenges a rows]
          exact left.trans right.symm
        simp [pairReward,left,right,agree]
      · simp [pairReward,both]
    _ = agreeMass x y := expect_indicator _ _
    _ ≤ _ := fixed_pair different

/-- The same fixed-pair bound holds for the actual adaptive measured sender,
including every malformed reply and abort. -/
theorem adaptive_pair {X : Type} (S : Sender X) {m k : ℕ} (position : ℕ) (s : X)
    {x y : Bits (k+m)} (different : x ≠ y) :
    expect (S.run m k position s) (score (pairReward x y)) ≤ ((2 : ℝ≥0∞)⁻¹)^m :=
  (run_le_deterministic S m k position s _).trans (strategy_pair _ different)

/-- Ordered distinct pairs from a fixed prior set of full labels. -/
def distinctPairs {Y : Type} (Γ : Finset Y) : Finset (Y × Y) :=
  (Γ ×ˢ Γ).filter fun p => p.1 ≠ p.2

theorem mem_distinctPairs {Y : Type} (Γ : Finset Y) {p : Y × Y} :
    p ∈ distinctPairs Γ ↔ p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ p.1 ≠ p.2 := by
  simp [distinctPairs,and_assoc]

theorem distinctPairs_card {Y : Type} (Γ : Finset Y) : (distinctPairs Γ).card = Γ.card * (Γ.card-1) := by
  classical
  have diagonal : ((Γ ×ˢ Γ).filter fun p => ¬ (p.1 ≠ p.2)) = Γ.image (fun x => (x,x)) := by
    ext p
    obtain ⟨x,y⟩ := p
    simp only [Finset.mem_filter,Finset.mem_product,not_not,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,_⟩,rfl⟩
      exact ⟨x,hx,rfl,rfl⟩
    · rintro ⟨a,ha,rfl,rfl⟩
      exact ⟨⟨ha,ha⟩,rfl⟩
  have sizes := Finset.card_filter_add_card_filter_not (s := Γ ×ˢ Γ) (fun p => p.1 ≠ p.2)
  change (distinctPairs Γ).card + _ = _ at sizes
  rw [diagonal,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),Finset.card_product] at sizes
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

private theorem two_le_pairs {m k : ℕ} (Γ : Finset (Bits (k+m))) (τ : PublicTranscript m k) :
    twoReward Γ τ ≤ ∑ p ∈ distinctPairs Γ, pairReward p.1 p.2 τ := by
  classical
  by_cases two : 2 ≤ compatibleCount Γ τ
  · have card : 1 < ((Finset.univ.image (lookup τ)) ∩ Γ).card := by
      rw [← compatibleCount_eq_card_image]
      omega
    obtain ⟨x,y,hitX,hitY,different⟩ := Finset.one_lt_card_iff.mp card
    have present : (x,y) ∈ distinctPairs Γ := (mem_distinctPairs Γ).mpr
      ⟨(Finset.mem_inter.mp hitX).2,(Finset.mem_inter.mp hitY).2,different⟩
    have left : compatible τ x := (compatible_iff_lookup τ x).mpr (by
      obtain ⟨z,_,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hitX).1
      exact ⟨z,eq⟩)
    have right : compatible τ y := (compatible_iff_lookup τ y).mpr (by
      obtain ⟨z,_,eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hitY).1
      exact ⟨z,eq⟩)
    simpa [twoReward,two,pairReward,left,right] using
      (Finset.single_le_sum (f := fun p => pairReward p.1 p.2 τ) (fun _ _ => zero_le) present)
  · simp [twoReward,two]

private theorem expect_sum {X Y : Type} (μ : PMF X) (pairs : Finset Y) (f : Y → X → ℝ≥0∞) :
    expect μ (fun x => ∑ y ∈ pairs, f y x) = ∑ y ∈ pairs, expect μ (f y) := by
  classical
  induction pairs using Finset.induction_on with
  | empty => simp
  | @insert p ps fresh ih =>
    simp only [Finset.sum_insert fresh,← ih]
    simp only [expect,mul_add,ENNReal.tsum_add]

/-- A fixed label set pays one `2⁻ᵐ` term per ordered distinct pair. -/
theorem strategy_two {m k : ℕ} (Γ : Finset (Bits (k+m))) (a : Strategy m k) :
    expect a.law (twoReward Γ) ≤ (distinctPairs Γ).card * ((2 : ℝ≥0∞)⁻¹)^m := by
  refine (expect_mono a.law (two_le_pairs Γ)).trans ?_
  rw [expect_sum]
  calc
    _ ≤ ∑ _p ∈ distinctPairs Γ, ((2 : ℝ≥0∞)⁻¹)^m := by
      apply Finset.sum_le_sum
      intro p member
      exact strategy_pair a ((mem_distinctPairs Γ).mp member).2.2
    _ = _ := by simp

theorem adaptive_two {X : Type} (S : Sender X) {m k : ℕ} (position : ℕ) (s : X)
    (Γ : Finset (Bits (k+m))) :
    expect (S.run m k position s) (score (twoReward Γ)) ≤ (distinctPairs Γ).card * ((2 : ℝ≥0∞)⁻¹)^m :=
  (run_le_deterministic S m k position s _).trans (strategy_two Γ _)

/-- The candidate set is fixed at the actual reached prefix before the
fresh rows. No continuation is sampled on the prior-abort branch. -/
theorem wire_two {X : Type} (C : NativeSenderOpening.Circuit) (live : Transcript → Bool)
    (offset m k position : ℕ) (μ : PMF (Option (X × WireState C))) (Γ : X → Finset (Bits (k+m))) :
    ((wireAfterPrefix C live offset m k position μ).map (prefixTwoTest Γ)) true ≤
      expect μ (fun p => p.elim 0 fun x => (distinctPairs (Γ x.1)).card * ((2 : ℝ≥0∞)⁻¹)^m) := by
  rw [← expect_indicator,wireAfterPrefix_eq]
  have same : (fun out : Option (X × (PublicTranscript m k × WireState C)) =>
      if prefixTwoTest Γ out then (1 : ℝ≥0∞) else 0) = prefixScore (fun x => twoReward (Γ x)) := by
    funext out
    rcases out with _ | ⟨x,τ,s⟩
    · rfl
    · by_cases two : 2 ≤ compatibleCount (Γ x) τ <;> simp [prefixTwoTest,prefixScore,twoReward,two]
  rw [same]
  exact afterPrefix_le (wireSender C live offset) m k position μ _ _ (fun x a => strategy_two (Γ x) a)

end
end OwfCommit.TriangularPairs
