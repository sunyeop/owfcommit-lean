import OwfCommit.Circuits.Adaptive.SenderLaw
import OwfCommit.Extraction.QueryReadout.Observer

/-!
# Recovering a query and a fixed-width measurement from one observer word

The high bit of a marked measurement is set. Its compact binary numeral
therefore keeps all the measurement bits, including leading zeroes. The
sender reserves two low zero bits. This gives a fixed address length
even when the original measurement is empty.
-/
namespace OwfCommit.PrintedCircuit.Static.Tag

open FiniteGateSet (basis)
open AdaptiveSender (address)
open CircuitDefer (record blank)
open NPRowCodec (encodeNat)
open RoundInputCodeBinary (encoded)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmSlice (take drop)
open WordAlgorithmSub (minus)
open WordAlgorithmSum (numEq)
open HonestImplementationBits (len)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000
set_option maxRecDepth 2200

theorem encode {X : Type} {r k : X → ℕ} {u : X → Message} {h : ∀ x, Bits (k x)}
    (F : Fits r u) (W : Computes r u (fun x => List.ofFn (h x))) :
    Computes r u (fun x => encodeNat (basis (k x) (h x)).val) := by
  apply QueryReadout.encode_index (q := k) (j := fun x => basis (k x) (h x)) F
  exact W.output (fun _ => by rw [Equiv.symm_apply_apply])

def mark {k : ℕ} (h : Bits k) : Bits (k+1) := Fin.cons true h

private theorem no_padding {m : ℕ} {v w : Message}
    (e : List.replicate m false ++ v = true :: w) : v = true :: w := by
  cases m with
  | zero => exact e
  | succ m => simp [List.replicate_succ] at e

theorem marked_repr {k : ℕ} (h : Bits k) :
    RoundInputCodeBinary.repr (record (mark h)).val =
      true :: (List.ofFn h ++ [false,false]) := by
  have p := ArgumentImplementationFields.pad (record (mark h))
  rw [record, Equiv.symm_apply_apply, List.ofFn_fin_append, mark, List.ofFn_cons,
    List.cons_append, show blank 2 = (fun _ : Fin 2 => false) from rfl, List.ofFn_const] at p
  exact no_padding p

theorem address_eq {k : ℕ} (h : Bits k) :
    address (mark h) =
      List.replicate (k+3) true ++ false :: true :: (List.ofFn h ++ [false,false]) := by
  rw [← AdaptiveSender.address_eq, encoded, marked_repr, GraphWire.frame]
  simp only [List.length_cons, List.length_append, List.length_ofFn, List.length_nil]

theorem address_length {k : ℕ} (h : Bits k) : (address (mark h)).length = 2*k+7 := by
  rw [address_eq]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_ofFn,
    List.length_nil]
  omega

theorem split {X : Type} {r k : X → ℕ} {u w : X → Message} {h : ∀ x, Bits (k x)}
    (F : Fits r u) (K : Computes r u (digits k))
    (V : Computes r u (fun x => w x ++ address (mark (h x)))) :
    Computes r u w ∧ Computes r u (fun x => List.ofFn (h x)) := by
  have L : Computes r u (digits fun x => (w x).length) := by
    apply numEq (minus F (len F V) (plus F (plus F K K) (number F 7)))
    intro x
    rw [List.length_append, address_length]
    omega
  have A : Computes r u (fun x => address (mark (h x))) :=
    (drop F V L).output (fun _ => List.drop_left)
  have B : Computes r u (fun x => List.ofFn (h x) ++ [false,false]) := by
    apply (drop F A (plus F K (number F 5))).output
    intro x
    rw [address_eq, show k x + 5 = (k x + 3) + 2 by rfl, ← List.drop_drop,
      List.drop_left' (List.length_replicate ..)]
    rfl
  exact ⟨(take F V L).output (fun _ => List.take_left),
    (take F B K).output (fun _ => List.take_left' List.length_ofFn)⟩

end OwfCommit.PrintedCircuit.Static.Tag
