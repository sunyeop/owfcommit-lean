import OwfCommit.Circuits.Printing.Address
import OwfCommit.Circuits.Printing.Clip
import OwfCommit.Machines.WordAlgorithms.Equal

/-!
# Reading one clipped query and measurement

The bit sender stores a framed address and the graph prover stores the
measurement directly. Both readers have a total implementation. They
right-pad a short payload with zeroes and ignore the whole payload if
the query fills the window.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (address)
open CircuitDefer (blank)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmSlice (take drop)
open WordAlgorithmSub (minus)
open WordAlgorithmSum (numEq)
open HonestImplementationBits (len)
open IndexedHashCircuitValid (sized of_sized)
open WordAlgorithmRelease (literal)
open WordAlgorithmBit (uniformBits)
open WordAlgorithmPredicate (natLt iteWord)
open GateArithmeticPacket (cat)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option maxRecDepth 2200

inductive Mode
  | bit
  | graph

namespace Mode

variable (f : Mode)

def code {m : ℕ} (h : Bits m) : Message :=
  match f with
  | .bit => address (Tag.mark h)
  | .graph => List.ofFn h

def bytes (m : ℕ) : ℕ :=
  match f with
  | .bit => 2*m+7
  | .graph => m

theorem length {m : ℕ} (h : Bits m) : (f.code h).length = f.bytes m := by
  cases f with
  | bit => exact Tag.address_length h
  | graph => exact List.length_ofFn

def «prefix» (L m : ℕ) (z : Message) : Message :=
  z.take (min L (z.length - f.bytes m))

theorem prefix_bound (L m : ℕ) (z : Message) : (f.prefix L m z).length ≤ L :=
  (List.length_take_le ..).trans (min_le_left ..)

theorem prefix_code {m : ℕ} (L : ℕ) (w : Message) (h : Bits m) :
    f.prefix L m (w ++ f.code h) = w.take L := by
  rw [Mode.prefix, List.length_append, f.length, Nat.add_sub_cancel,
    ← List.take_take, List.take_left]

private def offset (m : ℕ) : ℕ :=
  match f with
  | .bit => m+5
  | .graph => 0

private def padded (m : ℕ) (v : Message) : Bits m :=
  sized ((v ++ List.replicate m false).take m) (by simp)

private theorem padded_list (m : ℕ) (v : Message) :
    List.ofFn (padded m v) = (v ++ List.replicate m false).take m :=
  of_sized ..

private theorem recover {m : ℕ} (h : Bits m) :
    padded m ((f.code h).drop (f.offset m)) = h := by
  apply List.ofFn_injective
  rw [padded_list]
  cases f with
  | bit =>
    change (((address (Tag.mark h)).drop (m+5) ++ List.replicate m false).take m) = _
    rw [Tag.address_eq, show m+5 = (m+3)+2 by rfl, ← List.drop_drop,
      List.drop_left' (List.length_replicate ..)]
    change ((List.ofFn h ++ [false,false]) ++ List.replicate m false).take m = _
    rw [List.append_assoc]
    exact List.take_left' List.length_ofFn
  | graph =>
    change ((List.ofFn h).drop 0 ++ List.replicate m false).take m = _
    rw [List.drop_zero]
    exact List.take_left' List.length_ofFn

def value (L m : ℕ) (z : Message) : Bits m :=
  let p := f.prefix L m z
  if p.length < L then padded m ((z.drop p.length).drop (f.offset m)) else blank m

theorem value_code {m : ℕ} (L : ℕ) (w : Message) (h : Bits m) :
    f.value L m (w ++ f.code h) =
      if (w.take L).length < L then h else blank m := by
  simp only [value, f.prefix_code]
  split
  · rename_i short
    have le : w.length ≤ L := by rw [List.length_take] at short; omega
    rw [List.take_of_length_le le, List.drop_left, f.recover]
  · rfl

def test (z : Message) : Bool :=
  match f with
  | .bit => decide (z.take 2 = [true,true])
  | .graph => decide (z.take 1 = [false])

variable {X : Type} {r l m : X → ℕ} {u z : X → Message}

theorem bytes_computes (F : Fits r u) (M : Computes r u (digits m)) :
    Computes r u (digits fun x => f.bytes (m x)) := by
  cases f with
  | bit =>
    apply numEq (plus F (plus F M M) (number F 7))
    intro x
    simp only [bytes, two_mul]
  | graph => exact M

theorem prefix_computes (F : Fits r u) (L : Computes r u (digits l))
    (M : Computes r u (digits m)) (Z : Computes r u z) :
    Computes r u (fun x => f.prefix (l x) (m x) (z x)) := by
  apply (take F (take F Z (minus F (len F Z) (f.bytes_computes F M))) L).output
  intro x
  rw [List.take_take]
  rfl

private theorem offset_computes (F : Fits r u) (M : Computes r u (digits m)) :
    Computes r u (digits fun x => f.offset (m x)) := by
  cases f with
  | bit => exact plus F M (number F 5)
  | graph => exact number F 0

theorem value_computes (F : Fits r u) (L : Computes r u (digits l))
    (M : Computes r u (digits m)) (Z : Computes r u z) :
    Computes r u (fun x => List.ofFn (f.value (l x) (m x) (z x))) := by
  have P := len F (f.prefix_computes F L M Z)
  have V := drop F (drop F Z P) (f.offset_computes F M)
  have B := uniformBits F M false
  apply (iteWord F (natLt F P L) (take F (cat F V B) M) B).output
  intro x
  unfold value
  dsimp only
  split
  · exact (padded_list _ _).symm
  · exact (List.ofFn_const _ false).symm

theorem test_computes (F : Fits r u) (Z : Computes r u z) :
    Computes r u (fun x => [f.test (z x)]) := by
  cases f with
  | bit => exact WordAlgorithmEqual.words F (take F Z (number F 2)) (literal F [true,true])
  | graph => exact WordAlgorithmEqual.words F (take F Z (number F 1)) (literal F [false])

end Mode
end OwfCommit.PrintedCircuit.Static.Window
