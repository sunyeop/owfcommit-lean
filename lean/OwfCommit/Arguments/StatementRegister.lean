import OwfCommit.Model.CommitmentGames
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Encoding a public statement in a basis index

A self-delimiting code occupies the low bits of the joint basis index. The label and product
dimension recover the statement, private index and original dimension. Each statement bit
costs two qubits, with one more for the terminator.
-/
namespace OwfCommit.StatementRegister

/-- A statement bit begins with a one and places the bit value immediately above it. -/
def digit (b : Bool) : ℕ := if b then 3 else 1

/-- Read the statement from the least significant end of the basis index. -/
def tag : Message → ℕ
  | [] => 0
  | b :: rest => digit b + 4 * tag rest

/-- Two bits per statement bit, followed by a zero indicating the start of the private index. -/
def width (x : Message) : ℕ := 2 * 4 ^ x.length

theorem width_pos (x : Message) : 0 < width x := by
  simp [width, Nat.mul_pos_iff_of_pos_left (by decide : 0 < 2)]

theorem width_eq_pow (x : Message) : width x = 2 ^ (2 * x.length + 1) := by
  unfold width
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ']

private theorem width_cons (b : Bool) (x : Message) : width (b :: x) = 4 * width x := by
  simp only [width, List.length_cons, pow_succ]
  ring

theorem tag_lt (x : Message) : tag x < 4 ^ x.length := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    have hb : digit b < 4 := by cases b <;> decide
    simp only [tag, List.length_cons, pow_succ]
    omega

/-- The computational-basis state of the public statement register. -/
def index (x : Message) : Fin (width x) :=
  ⟨tag x, (tag_lt x).trans_le (by unfold width; omega)⟩

/-- Append the statement register as the low-order part of the private basis index. -/
def pack (x : Message) (j : ℕ) : ℕ := width x * j + tag x

theorem pack_nil (j : ℕ) : pack [] j = 2 * j := by simp [pack, width, tag]

theorem pack_cons (b : Bool) (x : Message) (j : ℕ) : pack (b :: x) j = digit b + 4 * pack x j := by
  simp only [pack, width_cons, tag]
  ring

/-- Decode a basis index without knowing the statement length or original private dimension.
    The first zero at the start of a codeword marks the terminating bit. The remaining high
    bits form the private index. -/
def unpack (k : ℕ) : Message × ℕ :=
  if h : k % 2 = 0 then ([], k / 2)
  else
    let rest := unpack (k / 4)
    (decide (k % 4 = 3) :: rest.1, rest.2)
termination_by k
decreasing_by
  exact Nat.div_lt_self (by omega) (by decide)

private theorem unpack_stop (j : ℕ) : unpack (2 * j) = ([], j) := by
  rw [unpack]
  have hm : (2 * j) % 2 = 0 := by omega
  have hd : (2 * j) / 2 = j := by omega
  simp [hm, hd]

private theorem unpack_bit (b : Bool) (j : ℕ) :
    unpack (digit b + 4 * j) = (b :: (unpack j).1, (unpack j).2) := by
  have hm : (digit b + 4 * j) % 2 ≠ 0 := by cases b <;> simp [digit] <;> omega
  have hd : (digit b + 4 * j) / 4 = j := by cases b <;> simp [digit] <;> omega
  have hb : decide ((digit b + 4 * j) % 4 = 3) = b := by cases b <;> simp [digit]
  rw [unpack]
  simp only [hm, dite_false, hd, hb]

@[simp] theorem unpack_pack (x : Message) (j : ℕ) : unpack (pack x j) = (x, j) := by
  induction x with
  | nil => rw [pack_nil, unpack_stop]
  | cons b rest ih => rw [pack_cons, unpack_bit, ih]

/-- Recover the statement, original basis index, and original register dimension from the
    product dimension and a single basis label. -/
def decode (padded k : ℕ) : Message × ℕ × ℕ :=
  let (x, j) := unpack k
  (x, j, padded / width x)

@[simp] theorem decode_pack (x : Message) (d j : ℕ) :
    decode (d * width x) (pack x j) = (x, j, d) := by
  rw [decode, unpack_pack]
  simp [Nat.mul_div_cancel _ (width_pos x)]

theorem finProd_value (x : Message) {d : ℕ} (j : Fin d) :
    (finProdFinEquiv (j, index x)).val = pack x j.val := by
  change tag x + width x * j.val = width x * j.val + tag x
  exact Nat.add_comm _ _

/-- The product embedding exposes enough information for the verifier to recover both public
    input and the original private register layout. -/
@[simp] theorem decode_basis (x : Message) {d : ℕ} (j : Fin d) :
    decode (d * width x) (finProdFinEquiv (j, index x)).val = (x, j.val, d) := by
  rw [finProd_value, decode_pack]

/-- The padded private register uses at most the original number of qubits plus the statement
    code, including its terminating bit. -/
theorem padded_clog_le (x : Message) (d : ℕ) :
    Nat.clog 2 (d * width x) ≤ Nat.clog 2 d + 2 * x.length + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [width_eq_pow, Nat.add_assoc, pow_add (2 : ℕ) (Nat.clog 2 d) (2 * x.length + 1)]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two d)

theorem padded_log_le (x : Message) (d : ℕ) :
    Nat.log 2 (d * width x) ≤ Nat.clog 2 d + 2 * x.length + 1 := by
  have h : d * width x ≤ 2 ^ (Nat.clog 2 d + 2 * x.length + 1) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mp (padded_clog_le x d)
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow Nat.one_lt_two _)

end OwfCommit.StatementRegister
