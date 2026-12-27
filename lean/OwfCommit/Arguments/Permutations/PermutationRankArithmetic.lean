import OwfCommit.Arguments.Permutations.PermutationTapeMachine

/-! Fixed-width Boolean arithmetic for the factoradic rank decoder. -/

namespace OwfCommit.PermutationRankArithmetic

open PermutationDecoder
open private OwfCommit.PermutationTapeMachine.binary_succ from OwfCommit.Arguments.Permutations.PermutationTapeMachine

abbrev unsigned {w : ℕ} (bits : Bits w) := (binary w bits).val

structure Difference (w : ℕ) where
  borrowed : Bool
  digits : Bits w
  gates : ℕ

/-- Unsigned ripple subtraction. The two XORs form the output bit, and the
five remaining gates compute the borrow into the more significant bit. -/
def subtract : {w : ℕ} → Bits w → Bits w → Difference w
  | 0, _, _ => ⟨false, Fin.elim0, 0⟩
  | _+1, x, y =>
    let low := subtract (Fin.tail x) (Fin.tail y)
    let take := (!x 0 && (y 0 || low.borrowed)) || (y 0 && low.borrowed)
    ⟨take, Fin.cons (xor (xor (x 0) (y 0)) low.borrowed) low.digits, low.gates + 7⟩

theorem subtract_gates {w : ℕ} (x y : Bits w) : (subtract x y).gates = 7*w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [subtract, ih, Nat.mul_succ]

theorem subtract_equation {w : ℕ} (x y : Bits w) :
    unsigned x + (if (subtract x y).borrowed then 2^w else 0) =
      unsigned y + unsigned (subtract x y).digits := by
  induction w with
  | zero =>
    have hx := (binary 0 x).isLt
    have hy := (binary 0 y).isLt
    have hz := (binary 0 (subtract x y).digits).isLt
    simp only [pow_zero] at hx hy hz
    change (binary 0 x).val + 0 = (binary 0 y).val + (binary 0 (subtract x y).digits).val
    omega
  | succ w ih =>
    have low := ih (Fin.tail x) (Fin.tail y)
    dsimp only [unsigned] at low
    simp only [unsigned, OwfCommit.PermutationTapeMachine.binary_succ w, subtract,
      Fin.cons_zero, Fin.tail_cons, pow_succ]
    cases hx : x 0 <;> cases hy : y 0 <;> cases hb : (subtract (Fin.tail x) (Fin.tail y)).borrowed <;>
      simp_all <;> omega

theorem borrow_iff {w : ℕ} (x y : Bits w) :
    (subtract x y).borrowed = true ↔ unsigned x < unsigned y := by
  have hx := (binary w x).isLt
  have hy := (binary w y).isLt
  have hd := (binary w (subtract x y).digits).isLt
  have he := subtract_equation x y
  dsimp only [unsigned] at he ⊢
  cases h : (subtract x y).borrowed with
  | false =>
    simp only [h, Bool.false_eq_true, ite_false, Nat.add_zero] at he
    simp only [Bool.false_eq_true, false_iff]
    omega
  | true =>
    simp only [h, ite_true] at he
    simp only [true_iff]
    omega

theorem unsigned_subtract {w : ℕ} (x y : Bits w) (h : unsigned y ≤ unsigned x) :
    unsigned (subtract x y).digits = unsigned x - unsigned y := by
  have he := subtract_equation x y
  have hb : (subtract x y).borrowed = false := Bool.eq_false_iff.mpr (fun t =>
    (Nat.not_lt.mpr h) ((borrow_iff x y).mp t))
  simp only [hb, Bool.false_eq_true, ite_false, Nat.add_zero] at he
  omega

structure Quotient (w : ℕ) where
  digit : ℕ
  remainder : Bits w
  gates : ℕ

/-- Apply a fixed number of subtract-and-select blocks. Once the remainder
is below the divisor, each later block retains it and adds a zero digit. -/
def divide {w : ℕ} (divisor : Bits w) : ℕ → Bits w → Quotient w
  | 0, rank => ⟨0, rank, 0⟩
  | fuel+1, rank =>
    let sub := subtract rank divisor
    let rest := Vector.ofFn fun i =>
      (sub.borrowed && rank i) || (!sub.borrowed && sub.digits i)
    let more := divide divisor fuel (fun i => rest[i.val]'i.isLt)
    ⟨more.digit + (if sub.borrowed then 0 else 1), more.remainder, more.gates + sub.gates + 4*w⟩

theorem divide_gates {w : ℕ} (divisor rank : Bits w) (fuel : ℕ) :
    (divide divisor fuel rank).gates = fuel*(11*w) := by
  induction fuel generalizing rank with
  | zero => simp [divide]
  | succ fuel ih => simp only [divide, ih, subtract_gates, Nat.succ_mul]; omega

private theorem divide_invariant {w : ℕ} (divisor rank : Bits w) (fuel : ℕ)
    (hr : unsigned rank < (fuel+1) * unsigned divisor) :
    let result := divide divisor fuel rank
    unsigned result.remainder < unsigned divisor ∧
      unsigned divisor * result.digit + unsigned result.remainder = unsigned rank := by
  induction fuel generalizing rank with
  | zero => simpa [divide] using hr
  | succ fuel ih =>
    by_cases hb : (subtract rank divisor).borrowed = true
    · have below := (borrow_iff rank divisor).mp hb
      have hsmall : unsigned rank < (fuel+1)*unsigned divisor := below.trans_le
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (unsigned divisor) (Nat.succ_pos fuel))
      have hh := ih rank hsmall
      simpa [divide, hb, Vector.getElem_ofFn] using hh
    · have hb' := Bool.eq_false_iff.mpr hb
      have hl : unsigned divisor ≤ unsigned rank := Nat.le_of_not_gt fun hn => hb ((borrow_iff ..).mpr hn)
      have subtractEq := unsigned_subtract rank divisor hl
      have hsmall : unsigned (subtract rank divisor).digits < (fuel+1)*unsigned divisor := by
        rw [Nat.succ_mul] at hr
        omega
      obtain ⟨below, eq⟩ := ih (subtract rank divisor).digits hsmall
      simp only [divide, hb', Vector.getElem_ofFn, Bool.false_and, Bool.not_false, Bool.true_and,
        Bool.false_or, Bool.false_eq_true, ite_false, Nat.mul_add, Nat.mul_one]
      refine ⟨below, ?_⟩
      change unsigned divisor * (divide divisor fuel (subtract rank divisor).digits).digit +
        unsigned divisor + unsigned (divide divisor fuel (subtract rank divisor).digits).remainder = _
      omega

theorem divide_correct {w : ℕ} (divisor rank : Bits w) (fuel : ℕ)
    (dpos : 0 < unsigned divisor) (hr : unsigned rank < (fuel+1) * unsigned divisor) :
    (divide divisor fuel rank).digit = unsigned rank / unsigned divisor ∧
      unsigned (divide divisor fuel rank).remainder = unsigned rank % unsigned divisor := by
  obtain ⟨below, eq⟩ := divide_invariant divisor rank fuel hr
  have result : unsigned rank / unsigned divisor = (divide divisor fuel rank).digit ∧
      unsigned rank % unsigned divisor = unsigned (divide divisor fuel rank).remainder :=
    (Nat.div_mod_unique dpos).mpr ⟨by rw [add_comm]; exact eq, below⟩
  obtain ⟨digit, remainder⟩ := result
  exact ⟨digit.symm, remainder.symm⟩

def factorialWord (h : ℕ) {w : ℕ} (fits : h.factorial < 2^w) : Bits w :=
  (binary w).symm ⟨h.factorial, fits⟩

@[simp] theorem factorialWord_value (h : ℕ) {w : ℕ} (fits : h.factorial < 2^w) :
    unsigned (factorialWord h fits) = h.factorial := by
  simp [unsigned, factorialWord]

private theorem factorial_fits {h w : ℕ} (fits : (h+1).factorial < 2^w) : h.factorial < 2^w :=
  (Nat.factorial_le (Nat.le_succ _)).trans_lt fits

def digitSplit (h : ℕ) {w : ℕ} (fits : (h+1).factorial < 2^w) (rank : Bits w) : Quotient w :=
  divide (factorialWord h (factorial_fits fits)) h rank

theorem digitSplit_correct (h : ℕ) {w : ℕ} (fits : (h+1).factorial < 2^w) (rank : Bits w)
    (hr : unsigned rank < (h+1).factorial) :
    (digitSplit h fits rank).digit = unsigned rank / h.factorial ∧
      unsigned (digitSplit h fits rank).remainder = unsigned rank % h.factorial := by
  unfold digitSplit
  have hp : 0 < unsigned (factorialWord h (factorial_fits fits)) := by
    simp only [factorialWord_value, Nat.factorial_pos]
  have hb : unsigned rank < (h+1) * unsigned (factorialWord h (factorial_fits fits)) := by
    simpa only [factorialWord_value, ← Nat.factorial_succ] using hr
  simpa only [factorialWord_value] using divide_correct _ rank h hp hb

def unrankBits : (h : ℕ) → {w : ℕ} → (fits : h.factorial < 2^w) → (rank : Bits w) →
    unsigned rank < h.factorial → HamiltonianProtocol.Relabeling h × ℕ
  | 0, _, _, _, _ => (Equiv.refl _, 0)
  | h+1, _, fits, rank, hr =>
    let split := digitSplit h fits rank
    have hd : split.digit < h+1 := by
      rw [(digitSplit_correct h fits rank hr).1, Nat.div_lt_iff_lt_mul (Nat.factorial_pos _)]
      rwa [← Nat.factorial_succ]
    have rem : unsigned split.remainder < h.factorial := by
      rw [(digitSplit_correct h fits rank hr).2]
      exact Nat.mod_lt _ (Nat.factorial_pos _)
    let rest := unrankBits h (factorial_fits fits) split.remainder rem
    (Equiv.Perm.decomposeFin.symm (⟨split.digit,hd⟩,rest.1), split.gates + rest.2)

theorem unrankBits_correct (h : ℕ) {w : ℕ} (fits : h.factorial < 2^w) (rank : Bits w)
    (hr : unsigned rank < h.factorial) : (unrankBits h fits rank hr).1 = unrank h ⟨unsigned rank, hr⟩ := by
  induction h generalizing rank with
  | zero => rfl
  | succ h ih =>
    rw [unrankBits, unrank]
    apply congrArg Equiv.Perm.decomposeFin.symm
    apply Prod.ext
    · apply Fin.ext
      exact (digitSplit_correct h fits rank hr).1
    · change (unrankBits h _ _ _).1 = unrank h ⟨unsigned rank % h.factorial, _⟩
      rw [ih]
      exact congrArg (unrank h) (Fin.ext (digitSplit_correct h fits rank hr).2)

/-- Bound the Boolean arithmetic in all digit divisions. Each recursive
level uses at most `h` subtract-and-select blocks of width `w`. -/
theorem unrankBits_gates_le (h : ℕ) {w : ℕ} (fits : h.factorial < 2^w) (rank : Bits w)
    (hr : unsigned rank < h.factorial) : (unrankBits h fits rank hr).2 ≤ 11*w*h^2 := by
  induction h generalizing rank with
  | zero => simp [unrankBits]
  | succ h ih =>
    simp only [unrankBits, digitSplit, divide_gates]
    have tail := ih (factorial_fits fits) (digitSplit h fits rank).remainder (by
      rw [(digitSplit_correct h fits rank hr).2]
      exact Nat.mod_lt _ (Nat.factorial_pos _))
    refine (Nat.add_le_add_left tail _).trans ?_
    have step : h + h^2 ≤ (h + 1)^2 := by nlinarith only
    calc
      _ = 11*w*(h+h^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ step

private theorem wide_fits (h : ℕ) : h.factorial < 2^(PermutationTapeMachine.width h+1) := by
  have hle := Nat.le_pow_clog Nat.one_lt_two h.factorial
  unfold PermutationTapeMachine.width
  rw [pow_succ]
  have hp : 0 < 2 ^ Nat.clog 2 h.factorial := by positivity
  omega

private theorem wide_value {w : ℕ} (rank : Bits w) : unsigned (Fin.cons false rank) = unsigned rank := by
  simp [unsigned, OwfCommit.PermutationTapeMachine.binary_succ]

/-- Unrank an accepted tape using only bounded digit divisions. The leading
zero leaves room for the public factorial divisors even at power-of-two sizes. -/
def decode (h : ℕ) (rank : PermutationTapeMachine.Trial h) (hr : unsigned rank < h.factorial) :
    HamiltonianProtocol.Relabeling h × ℕ :=
  unrankBits h (wide_fits h) (Fin.cons false rank) (by rw [wide_value]; exact hr)

theorem decode_correct (h : ℕ) (rank : PermutationTapeMachine.Trial h) (hr : unsigned rank < h.factorial) :
    (decode h rank hr).1 = unrank h ⟨unsigned rank, hr⟩ := by
  rw [decode, unrankBits_correct]
  exact congrArg (unrank h) (Fin.ext (wide_value rank))

theorem decode_gates_le (h : ℕ) (rank : PermutationTapeMachine.Trial h) (hr : unsigned rank < h.factorial) :
    (decode h rank hr).2 ≤ 11*(h+1)^4 := by
  have width_le : PermutationTapeMachine.width h ≤ h^2 := by
    simpa only [one_mul] using bits_bound h 1
  have hsq : h^2 ≤ (h+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have wide : PermutationTapeMachine.width h+1 ≤ (h+1)^2 :=
    (Nat.add_le_add_right width_le 1).trans (by nlinarith [Nat.zero_le h])
  apply (unrankBits_gates_le h (wide_fits h) (Fin.cons false rank) _).trans
  calc
    _ ≤ 11*(h+1)^2*(h+1)^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ wide) hsq
    _ = _ := by ring

end OwfCommit.PermutationRankArithmetic
