import OwfCommit.Extraction.CHV.PivotController
import OwfCommit.Arguments.Provers.FastBinary

/-! The native outcome label is binary. Only the length of its shortest
binary representation is written in unary. -/
namespace OwfCommit.CHVPivotOutcomeDigits

open ClassicalInteraction NPRowCodec
open FiniteGateSet (basis)

set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NPRowCodec.natBits OwfCommit.NPRowCodec.natBits_length
  OwfCommit.NPRowCodec.unary from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.NPFastBinary.ofFn_digits from OwfCommit.Arguments.Provers.FastBinary

def digitWidth (x : ℕ) : ℕ := Nat.clog 2 (x+1)
def digits (x : ℕ) : Message := OwfCommit.NPRowCodec.natBits (digitWidth x) x

@[simp] theorem digits_length (x : ℕ) : (digits x).length = digitWidth x :=
  OwfCommit.NPRowCodec.natBits_length ..

theorem width_le (e : ℕ) (a : Fin (2^e)) : digitWidth a.val ≤ e :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr a.isLt

theorem encodeNat_digits (x : ℕ) :
    encodeNat x = List.replicate (digitWidth x) true ++ false :: digits x := by
  simp [encodeNat, OwfCommit.NPRowCodec.unary, digitWidth, digits, List.append_assoc]

private theorem natBits_pad (pad width x : ℕ) (fit : x < 2^width) :
    OwfCommit.NPRowCodec.natBits (pad+width) x =
      List.replicate pad false ++ OwfCommit.NPRowCodec.natBits width x := by
  induction pad with
  | zero => simp
  | succ pad ih =>
    have small : x < 2^(pad+width) :=
      fit.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
    rw [Nat.succ_add, OwfCommit.NPRowCodec.natBits, Nat.mod_eq_of_lt small, ih]
    simp [List.replicate_succ,Nat.not_le_of_lt small]

/-- Delete exactly the leading zeros of the genuine, big-endian environment
word to obtain the digits written in the original observer request. -/
theorem environment_digits (e : ℕ) (a : Fin (2^e)) :
    List.ofFn ((basis e).symm a) =
      List.replicate (e-digitWidth a.val) false ++ digits a.val := by
  have fit : a.val < 2^digitWidth a.val := Nat.le_pow_clog Nat.one_lt_two (a.val+1)
  have same := natBits_pad (e-digitWidth a.val) (digitWidth a.val) a.val fit
  rw [Nat.sub_add_cancel (width_le e a)] at same
  exact (OwfCommit.NPFastBinary.ofFn_digits e a).trans same

theorem digits_first (a : ℕ) (positive : digitWidth a ≠ 0) :
    (digits a).head? = some true := by
  cases h : digitWidth a with
  | zero => exact (positive h).elim
  | succ k =>
    have enough : 2^k ≤ a := by
      by_contra! small
      have bound : digitWidth a ≤ k :=
        (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr small
      omega
    simp [digits,h,OwfCommit.NPRowCodec.natBits,enough]

/-- Even when the raw label can be as large as (2^e-1), the actual
observer label has length at most (2e+1). -/
theorem encodeNat_bound (e : ℕ) (a : Fin (2^e)) :
    (encodeNat a.val).length ≤ 2*e+1 := by
  rw [encodeNat_length]
  have := width_le e a
  unfold digitWidth at this
  omega

end OwfCommit.CHVPivotOutcomeDigits
