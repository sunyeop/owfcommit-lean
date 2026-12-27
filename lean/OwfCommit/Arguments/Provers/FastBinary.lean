import OwfCommit.Arguments.Provers.RowCodec
import OwfCommit.Arguments.Permutations.PermutationTapeMachine

/-! The same binary ordering as `PermutationDecoder.binary`, with its
evaluation using the row codec's direct digit recursion. -/
namespace OwfCommit.NPFastBinary

open private OwfCommit.NPRowCodec.natBits OwfCommit.NPRowCodec.natBits_length
  OwfCommit.NPRowCodec.parseDigits OwfCommit.NPRowCodec.parseDigits_append from OwfCommit.Arguments.Provers.RowCodec
open private OwfCommit.PermutationTapeMachine.binary_succ from OwfCommit.Arguments.Permutations.PermutationTapeMachine

set_option backward.isDefEq.respectTransparency false

private theorem parse_ofFn (w : ℕ) (bits : Bits w) :
    OwfCommit.NPRowCodec.parseDigits w (List.ofFn bits) = some ((PermutationDecoder.binary w bits).val,[]) := by
  induction w with
  | zero => simp [OwfCommit.NPRowCodec.parseDigits]
  | succ w ih =>
    have tail : (fun i : Fin w => bits i.succ) = Fin.tail bits := rfl
    rw [List.ofFn_succ,tail,OwfCommit.NPRowCodec.parseDigits,ih,OwfCommit.PermutationTapeMachine.binary_succ]
    cases bits 0 <;> simp [Nat.add_comm]

private def number (w : ℕ) (bits : Bits w) : Fin (2^w) :=
  ⟨((OwfCommit.NPRowCodec.parseDigits w (List.ofFn bits)).map Prod.fst).getD 0,by
    rw [parse_ofFn]
    exact (PermutationDecoder.binary w bits).isLt⟩

private theorem number_eq (w : ℕ) (bits : Bits w) : number w bits = PermutationDecoder.binary w bits := by
  apply Fin.ext
  change ((OwfCommit.NPRowCodec.parseDigits w (List.ofFn bits)).map Prod.fst).getD 0 = _
  rw [parse_ofFn]
  rfl

private def digits (w : ℕ) (i : Fin (2^w)) : Bits w :=
  let word := OwfCommit.NPRowCodec.natBits w i.val
  fun j => word.get (Fin.cast (OwfCommit.NPRowCodec.natBits_length w i.val).symm j)

private theorem ofFn_digits (w : ℕ) (i : Fin (2^w)) :
    List.ofFn (digits w i) = OwfCommit.NPRowCodec.natBits w i.val := by
  let word := OwfCommit.NPRowCodec.natBits w i.val
  have length : word.length = w := OwfCommit.NPRowCodec.natBits_length w i.val
  change List.ofFn (fun j => word.get (Fin.cast length.symm j)) = word
  exact (List.ofFn_congr length word.get).symm.trans (List.ofFn_get word)

private theorem number_digits (w : ℕ) (i : Fin (2^w)) : number w (digits w i) = i := by
  apply Fin.ext
  change ((OwfCommit.NPRowCodec.parseDigits w (List.ofFn (digits w i))).map Prod.fst).getD 0 = i.val
  rw [ofFn_digits,← List.append_nil (OwfCommit.NPRowCodec.natBits w i.val),
    OwfCommit.NPRowCodec.parseDigits_append w i.val i.isLt []]
  rfl

/-- Encode and decode big-endian binary words by direct digit recursion. -/
def binary (w : ℕ) : Bits w ≃ Fin (2^w) where
  toFun := number w
  invFun := digits w
  left_inv bits := (PermutationDecoder.binary w).injective (by
    simp only [← number_eq w,number_digits])
  right_inv := number_digits w

theorem binary_eq (w : ℕ) : binary w = PermutationDecoder.binary w :=
  Equiv.ext (number_eq w)

end OwfCommit.NPFastBinary
