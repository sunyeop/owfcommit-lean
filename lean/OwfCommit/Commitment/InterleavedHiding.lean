import OwfCommit.Hashing.IHHiding

/-!
# Collision probability of interleaved classical protocols

The hidden local inputs include the complete private tapes. Receiver choices may
depend on the whole public history. Tape weights are kept unnormalized, so the
same run can include zero-probability histories and aborts.
-/

namespace OwfCommit.InterleavedHiding

open scoped BigOperators
open InteractiveHashing (sqrtCollision)

noncomputable section

variable {X Y M I : Type}

/-- Restrict the mass on a sender's hidden input and tape to a public message. -/
def restrict (msg : X → M) (m : M) (p : X → ℝ) : X → ℝ := by
  classical
  exact fun x => if msg x = m then p x else 0

/-- Push a hidden tape law through a deterministic output readout. -/
def push [Fintype X] (out : X → Y) (p : X → ℝ) : Y → ℝ := by
  classical
  exact fun y => ∑ x, if out x = y then p x else 0

/-- A finite honest local protocol, with one fixed hidden tape. -/
inductive Protocol (X Y M : Type)
  | done (out : X → Y)
  | abort
  | send (msg : X → M) (next : M → Protocol X Y M)
  | receive (next : M → Protocol X Y M)

namespace Protocol

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M]

/-- Bellman envelope of the sum of terminal unnormalized collision norms.
Sender messages split tape mass. Receiver moves select a continuation. -/
def value : Protocol X Y M → (X → ℝ) → ℝ
  | .done out, p => sqrtCollision (push out p)
  | .abort, _ => 0
  | .send msg next, p => ∑ m, value (next m) (restrict msg m p)
  | .receive next, p => Finset.univ.sup' Finset.univ_nonempty (fun m => value (next m) p)

theorem value_nonneg (P : Protocol X Y M) (p : X → ℝ) : 0 ≤ P.value p := by
  induction P generalizing p with
  | done => exact Real.sqrt_nonneg _
  | abort => exact le_rfl
  | send msg next ih => exact Finset.sum_nonneg (fun m _ => ih m _)
  | receive next ih =>
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (ih m _).trans (Finset.le_sup' (fun m => value (next m) p) (Finset.mem_univ m))

/-- Scores that an actual deterministic receiver continuation can attain. -/
inductive Attains : Protocol X Y M → (X → ℝ) → ℝ → Prop
  | done (out : X → Y) (p : X → ℝ) : Attains (.done out) p (sqrtCollision (push out p))
  | abort (p : X → ℝ) : Attains .abort p 0
  | send (msg : X → M) (next : M → Protocol X Y M) (p : X → ℝ) (g : M → ℝ)
      (h : ∀ m, Attains (next m) (restrict msg m p) (g m)) :
      Attains (.send msg next) p (∑ m, g m)
  | receive (next : M → Protocol X Y M) (p : X → ℝ) (m : M) (g : ℝ)
      (h : Attains (next m) p g) : Attains (.receive next) p g

/-- Finiteness makes the standalone optimum attainable. Thus an upper bound
against all deterministic standalone receivers bounds this envelope. -/
theorem attains_value (P : Protocol X Y M) (p : X → ℝ) : P.Attains p (P.value p) := by
  induction P generalizing p with
  | done out => exact Attains.done out p
  | abort => exact Attains.abort p
  | send msg next ih => exact Attains.send msg next p _ (fun m => ih m _)
  | receive next ih =>
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m => (next m).value p)
    change Attains (.receive next) p (Finset.univ.sup' Finset.univ_nonempty fun m => (next m).value p)
    rw [hm]
    exact Attains.receive next p m _ (ih m p)

end Protocol

/-- One realized tree of public histories. The receiver can perform arbitrary
randomized scheduling actions and choose the selected session's next reply.
Sender messages are computed by that session alone. -/
inductive Run [DecidableEq I] : (I → Protocol X Y M) → Type _
  | abort (s : I → Protocol X Y M) : Run s
  | done (out : I → X → Y) : Run (fun i => .done (out i))
  | choose (s : I → Protocol X Y M) (q : M → ℝ) (hq : ∀ m, 0 ≤ q m)
      (next : M → Run s) : Run s
  | send (s : I → Protocol X Y M) (i : I) (msg : X → M) (localNext : M → Protocol X Y M)
      (legal : s i = .send msg localNext)
      (next : ∀ m, Run (Function.update s i (localNext m))) : Run s
  | receive (s : I → Protocol X Y M) (i : I) (localNext : M → Protocol X Y M)
      (legal : s i = .receive localNext) (q : M → ℝ) (hq : ∀ m, 0 ≤ q m)
      (next : ∀ m, Run (Function.update s i (localNext m))) : Run s

namespace Run

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [DecidableEq I] [Fintype I]

variable {s : I → Protocol X Y M}

/-- All measured receiver branches have total mass at most one. Any missing
mass is an abort. Every scheduled receiver action may depend on its history. -/
def valid : {s : I → Protocol X Y M} → Run s → Prop
  | _, .abort _ => True
  | _, .done _ => True
  | _, .choose _ q _ next => (∑ m, q m) ≤ 1 ∧ ∀ m, valid (next m)
  | _, .send _ _ _ _ _ next => ∀ m, valid (next m)
  | _, .receive _ _ _ _ q _ next => (∑ m, q m) ≤ 1 ∧ ∀ m, valid (next m)

/-- Full public paths, retaining every receiver and sender branch. -/
def Path : {s : I → Protocol X Y M} → Run s → Type
  | _, .abort _ => Unit
  | _, .done _ => Unit
  | _, .choose _ _ _ next => Σ m, Path (next m)
  | _, .send _ _ _ _ _ next => Σ m, Path (next m)
  | _, .receive _ _ _ _ _ _ next => Σ m, Path (next m)

@[instance_reducible] def pathFintype : {s : I → Protocol X Y M} → (R : Run s) → Fintype R.Path
  | _, .abort _ => inferInstanceAs (Fintype Unit)
  | _, .done _ => inferInstanceAs (Fintype Unit)
  | _, .choose _ _ _ next =>
    letI : ∀ m : M, Fintype (next m).Path := fun m => pathFintype (next m)
    inferInstanceAs (Fintype (Σ m : M, (next m).Path))
  | _, .send _ _ _ _ _ next =>
    letI : ∀ m : M, Fintype (next m).Path := fun m => pathFintype (next m)
    inferInstanceAs (Fintype (Σ m : M, (next m).Path))
  | _, .receive _ _ _ _ _ _ next =>
    letI : ∀ m : M, Fintype (next m).Path := fun m => pathFintype (next m)
    inferInstanceAs (Fintype (Σ m : M, (next m).Path))

instance pathFinite (R : Run s) : Fintype R.Path := pathFintype R

/-- Joint mass of a completed public path and the vector of private outputs.
The prior distribution of complete hidden tapes is the product law. -/
def joint : {s : I → Protocol X Y M} → (R : Run s) →
    (I → X → ℝ) → R.Path → (I → Y) → ℝ
  | _, .abort _, _, _, _ => 0
  | _, .done out, p, _, y => ∏ i, push (out i) (p i) (y i)
  | _, .choose _ q _ next, p, t, y => q t.1 * joint (next t.1) p t.2 y
  | _, .send _ i msg _ _ next, p, t, y =>
    joint (next t.1) (Function.update p i (restrict msg t.1 (p i))) t.2 y
  | _, .receive _ _ _ _ q _ next, p, t, y => q t.1 * joint (next t.1) p t.2 y

/-- The factors of a completed path: the product of receiver transition
weights and the unnormalized local output laws after the observed messages. -/
def factors : {s : I → Protocol X Y M} → (R : Run s) →
    (I → X → ℝ) → R.Path → ℝ × (I → Y → ℝ)
  | _, .abort _, _, _ => (0, fun _ _ => 0)
  | _, .done out, p, _ => (1, fun i => push (out i) (p i))
  | _, .choose _ q _ next, p, t =>
    let f := factors (next t.1) p t.2
    (q t.1 * f.1, f.2)
  | _, .send _ i msg _ _ next, p, t =>
    factors (next t.1) (Function.update p i (restrict msg t.1 (p i))) t.2
  | _, .receive _ _ _ _ q _ next, p, t =>
    let f := factors (next t.1) p t.2
    (q t.1 * f.1, f.2)

omit [Fintype Y] [Fintype M] [Nonempty M] in
theorem joint_factors (R : Run s) (p : I → X → ℝ) (t : R.Path) (y : I → Y) :
    R.joint p t y = (R.factors p t).1 * ∏ i, (R.factors p t).2 i (y i) := by
  induction R generalizing p with
  | abort => exact (zero_mul _).symm
  | done => exact (one_mul _).symm
  | choose s q hq next ih =>
    obtain ⟨m, t⟩ := t
    simp only [joint, factors]
    rw [ih m p t, mul_assoc]
  | send s i msg localNext legal next ih =>
    obtain ⟨m, t⟩ := t
    exact ih m _ t
  | receive s i localNext legal q hq next ih =>
    obtain ⟨m, t⟩ := t
    simp only [joint, factors]
    rw [ih m p t, mul_assoc]

omit [Fintype M] [Nonempty M] in
/-- At every positive-probability completed transcript, the posterior on
the tuple of private outputs is the product of the local posteriors. -/
theorem posterior_factors (R : Run s) (p : I → X → ℝ) (t : R.Path) (y : I → Y)
    (positive : 0 < ∑ z, R.joint p t z) :
    R.joint p t y / (∑ z, R.joint p t z) =
      ∏ i, (R.factors p t).2 i (y i) / ∑ x, (R.factors p t).2 i x := by
  simp_rw [joint_factors R p t, ← Finset.mul_sum, ← Fintype.prod_sum (R.factors p t).2] at positive ⊢
  rw [Finset.prod_div_distrib, mul_div_mul_left _ _ (left_ne_zero_of_mul positive.ne')]

/-- The original-weight mean collision quantity, including zero for abort. -/
def collision (R : Run s) (p : I → X → ℝ) : ℝ := ∑ t : R.Path, sqrtCollision (R.joint p t)

theorem sqrtCollision_mul {A : Type*} [Fintype A] (q : ℝ) (hq : 0 ≤ q)
    (w : A → ℝ) : sqrtCollision (fun a => q * w a) = q * sqrtCollision w := by
  unfold sqrtCollision
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]

private theorem sqrtCollision_product (w : I → Y → ℝ) :
    sqrtCollision (fun y : I → Y => ∏ i, w i (y i)) = ∏ i, sqrtCollision (w i) := by
  unfold sqrtCollision
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i y => w i y ^ 2),
    Real.sqrt_prod _ (fun i _ => Finset.sum_nonneg fun y _ => sq_nonneg _)]

omit [Nonempty M] in
private theorem collision_choose (q : M → ℝ) (hq : ∀ m, 0 ≤ q m)
    (next : M → Run s) (p : I → X → ℝ) :
    (Run.choose s q hq next).collision p = ∑ m, q m * (next m).collision p := by
  simp only [collision]
  change (∑ t : Σ m : M, (next m).Path, sqrtCollision (fun y => q t.1 * (next t.1).joint p t.2 y)) = _
  simp only [Fintype.sum_sigma, sqrtCollision_mul _ (hq _), Finset.mul_sum]

omit [Nonempty M] in
private theorem collision_send (i : I) (msg : X → M) (localNext : M → Protocol X Y M)
    (legal : s i = .send msg localNext) (next : ∀ m, Run (Function.update s i (localNext m)))
    (p : I → X → ℝ) : (Run.send s i msg localNext legal next).collision p =
      ∑ m, (next m).collision (Function.update p i (restrict msg m (p i))) := by
  simp only [collision]
  change (∑ t : Σ m : M, (next m).Path, sqrtCollision ((next t.1).joint
    (Function.update p i (restrict msg t.1 (p i))) t.2)) = _
  rw [Fintype.sum_sigma]

omit [Nonempty M] in
private theorem collision_receive (i : I) (localNext : M → Protocol X Y M)
    (legal : s i = .receive localNext) (q : M → ℝ) (hq : ∀ m, 0 ≤ q m)
    (next : ∀ m, Run (Function.update s i (localNext m))) (p : I → X → ℝ) :
    (Run.receive s i localNext legal q hq next).collision p = ∑ m, q m * (next m).collision p := by
  simp only [collision]
  change (∑ t : Σ m : M, (next m).Path, sqrtCollision (fun y => q t.1 * (next t.1).joint p t.2 y)) = _
  simp only [Fintype.sum_sigma, sqrtCollision_mul _ (hq _), Finset.mul_sum]

private theorem prod_update_value (p : I → X → ℝ) (i : I) (P : Protocol X Y M)
    (w : X → ℝ) :
    (∏ j, (Function.update s i P j).value (Function.update p i w j)) =
      P.value w * ∏ j ∈ Finset.univ.erase i, (s j).value (p j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The product of local Bellman envelopes is a supermartingale in
unnormalized form. Receiver kernels can be new at every public path. -/
theorem collision_le_value (R : Run s) (hR : R.valid) (p : I → X → ℝ) :
    R.collision p ≤ ∏ i, (s i).value (p i) := by
  induction R generalizing p with
  | abort s =>
    simp only [collision, joint, sqrtCollision, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      Real.sqrt_zero]
    exact Finset.prod_nonneg fun i _ => (s i).value_nonneg (p i)
  | done out =>
    change (∑ t : Unit, sqrtCollision (fun y : I → Y => ∏ i, push (out i) (p i) (y i))) ≤
      ∏ i, sqrtCollision (push (out i) (p i))
    simp only [sqrtCollision_product, Fintype.sum_unique]
    exact le_rfl
  | choose s q hq next ih =>
    rw [collision_choose]
    exact (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ih m (hR.2 m) _) (hq m)).trans (by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (s i).value_nonneg (p i)) hR.1)
  | send s i msg localNext legal next ih =>
    rw [collision_send]
    refine (Finset.sum_le_sum fun m _ => ih m (hR m) _).trans_eq ?_
    simp_rw [prod_update_value, ← Finset.sum_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), legal, Protocol.value]
  | receive s i localNext legal q hq next ih =>
    rw [collision_receive]
    refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ih m (hR.2 m) _) (hq m)).trans ?_
    have hnext (m : M) : (∏ j, (Function.update s i (localNext m) j).value (p j)) ≤
        ∏ j, (s j).value (p j) := by
      have upd : Function.update p i (p i) = p := Function.update_eq_self i p
      conv_lhs => rw [← upd]
      rw [prod_update_value, ← Finset.mul_prod_erase Finset.univ (fun j => (s j).value (p j))
        (Finset.mem_univ i), legal, Protocol.value]
      exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun m => (localNext m).value (p i))
        (Finset.mem_univ m)) (Finset.prod_nonneg fun j _ => (s j).value_nonneg (p j))
    exact (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hnext m) (hq m)).trans (by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => (s i).value_nonneg (p i)) hR.1)

/-- Independent honest tapes retain the multiplicative standalone bound under
arbitrary finite interleaving, including adaptive receiver schedules. -/
theorem collision_le_product (R : Run s) (hR : R.valid) (p : I → X → ℝ) (a : I → ℝ)
    (standalone : ∀ i g, (s i).Attains (p i) g → g ≤ a i) :
    R.collision p ≤ ∏ i, a i := by
  refine (collision_le_value R hR p).trans ?_
  exact Finset.prod_le_prod₀ (fun i _ => (s i).value_nonneg (p i))
    (fun i _ => standalone i _ ((s i).attains_value (p i)))

end Run

end

end OwfCommit.InterleavedHiding
