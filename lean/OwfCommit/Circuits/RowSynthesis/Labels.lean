import OwfCommit.Circuits.RowSynthesis.Projection
import OwfCommit.Recording.PhaseProbes.Fields
import OwfCommit.Circuits.Gates.FiniteGateSet

/-! Bit equivalences for the fair registers, with the exact big-endian
serials expected by the phase machines. -/
namespace OwfCommit.RowSynthesisLabels

open FiniteGateSet RowSynthesisCoin RowSynthesisProjection
open PhaseProbeFields (serial)
open private OwfCommit.NPFastBinary.ofFn_digits from OwfCommit.Arguments.Provers.FastBinary
open scoped Classical
noncomputable section

def bit : Bool ≃ Bits 1 where
  toFun x := fun _ => x
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)

def ticket (c : Coin) : c.Ticket ≃ Bits c.bits :=
  c.serial.trans (basis c.bits).symm

def label (w : ℕ) (c : Coin) : Label w c ≃ Bits (w+c.bits) :=
  (Equiv.prodCongr (Equiv.refl _) (ticket c)).trans (Fin.appendEquiv w c.bits)

def grid (k : ℕ) : (Fin (2^k) × Bool) ≃ Bits (k+1) :=
  (Equiv.prodCongr (basis k).symm bit).trans (Fin.appendEquiv k 1)

theorem bit_serial (b : Bool) : List.ofFn (bit b) = [b] := by simp [List.ofFn_succ,bit]

theorem ticket_serial (c : Coin) (t : c.Ticket) :
    List.ofFn (ticket c t) = serial c.bits (c.rank t) :=
  OwfCommit.NPFastBinary.ofFn_digits _ _

theorem label_serial {w : ℕ} (c : Coin) (l : Label w c) :
    List.ofFn (label w c l) = List.ofFn l.1 ++ serial c.bits (c.rank l.2) := by
  change List.ofFn (Fin.append l.1 (ticket c l.2)) = _
  rw [List.ofFn_add]
  simp [ticket_serial]

theorem grid_serial (k : ℕ) (z : Fin (2^k) × Bool) :
    List.ofFn (grid k z) = serial k z.1 ++ [z.2] := by
  change List.ofFn (Fin.append ((basis k).symm z.1) (bit z.2)) = _
  rw [List.ofFn_add]
  have h : List.ofFn ((basis k).symm z.1) = serial k z.1 :=
    OwfCommit.NPFastBinary.ofFn_digits _ _
  simp [h,bit]

end
end OwfCommit.RowSynthesisLabels
