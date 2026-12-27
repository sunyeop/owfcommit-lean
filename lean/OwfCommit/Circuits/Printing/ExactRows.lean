import OwfCommit.Circuits.Printing.Raw
import OwfCommit.Circuits.Printing.False

/-!
# The physical measurement has precisely the old nonzero rows

The embedding specifies every retained work bit and every classical
measurement in order. It also specifies all scratch, padding and public
wires. Reading the old observation requires only a prefix of this word.
-/
namespace OwfCommit.PrintedCircuit.Static

open ClassicalInteraction
open CircuitDefer (Program Valid)
open FreshAncilla (address address_injective bits suffix results slice
  operator_record operator_outside)
open FiniteGateSet (basis)
open CircuitDefer (record_bits)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

variable {q w s : ℕ} {v : Message}

namespace Family

variable (F : Family)

def liftRow (e : q+w+s+2 ≤ F.data v.length) :
    Fin (2^w * 2^s) ↪ Fin (2^F.extra v.length q) where
  toFun i := F.rows (grouping q w s) e (address w s i,F.rest v.get (q+w+s+2))
  inj' := fun _ _ h => address_injective w s (congrArg Prod.fst ((F.rows _ e).injective h))

def observe (e : q+w+s+2 ≤ F.data v.length) (x : Bits (F.extra v.length q)) : Bits (w+s) :=
  fun i => x (Fin.castLE (by unfold extra; omega) i)

variable (e : q+w+s+2 ≤ F.data v.length)

theorem observe_bits (x : Bits (F.extra v.length q)) :
    List.ofFn (F.observe e x) = (List.ofFn x).take (w+s) := by
  ext i
  simp only [List.getElem?_ofFn,List.getElem?_take,observe]
  have extra_le : w+s ≤ F.extra v.length q := by unfold extra; omega
  split_ifs <;> first | rfl | omega

theorem observe_lift (i : Fin (2^w * 2^s)) :
    F.observe e ((basis _).symm (F.liftRow e i)) =
      bits (results w s i).1 (results w s i).2 := by
  apply List.ofFn_injective
  rw [observe_bits]
  dsimp only [liftRow,Function.Embedding.coeFn_mk]
  rw [F.bits_rows (grouping q w s) e,address,suffix,record_bits,List.append_assoc]
  apply List.take_left'
  simp

end Family

variable {F : Family} {W : Writer} {A : Program (q+w) s}
  (h : Clean W F) (a : W.output v = (deferred A).packet.code)
  (e : q+w+s+2 ≤ F.data v.length) (ok : Valid A)

include h a ok in
theorem Clean.lifted (i : Fin (2^w * 2^s)) :
    F.K v.get (F.reduced (grouping q w s) e) (F.liftRow e i) =
      slice A (results w s i).1 (results w s i).2 := by
  dsimp only [Family.liftRow,Function.Embedding.coeFn_mk]
  rw [h.raw a e,ite_eq_left rfl,address,operator_record A ok]

include h a ok in
theorem Clean.zero (j : Fin (2^F.extra v.length q)) (miss : j ∉ Set.range (F.liftRow e)) :
    F.K v.get (F.reduced (grouping q w s) e) j = 0 := by
  obtain ⟨⟨b,z⟩,rfl⟩ := (F.rows (grouping q w s) e).surjective j
  rw [h.raw a e]
  split
  · rename_i eq
    apply operator_outside A ok b
    intro u t f
    apply miss
    refine ⟨(results w s).symm (u,t),?_⟩
    simp only [Family.liftRow,Function.Embedding.coeFn_mk,address,
      Equiv.apply_symm_apply,eq,f]
  · rfl

end
end OwfCommit.PrintedCircuit.Static
