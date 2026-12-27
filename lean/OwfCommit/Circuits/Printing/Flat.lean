import OwfCommit.Circuits.Printing.Slot
import OwfCommit.Circuits.Simulation.SimulatorSource

/-!
# A clean, trailing register for the entire simulation

Concatenation associates differently in the execution word and in the
partial trace. The basis change here just rebrackets the same ordered
bits. Each stage uses a disjoint part of the initial zero suffix.
-/
namespace OwfCommit.PrintedCircuit

open VerifierInputWalk (Steps)
open CHVStartupWirePadding (pairBasis padWord padStep_raw)
open CircuitGates (Circuit)
open CircuitSimulatorTrace (coord outcome)
open GateStream (rawStep)
open SimulatorCost (run)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000
set_option maxRecDepth 2800

variable {p l w n m : ℕ}

def move (h : n = m) (u : Steps n) : Steps m := cast (congrArg Steps h) u

theorem move_raw (h : n = m) (u : Steps n) :
    (move h u).map rawStep = u.map rawStep := by subst m; rfl

theorem move_entry (h : n = m) (u : Steps n) (i j : Fin (2^n)) :
    run (move h u) (Fin.cast (congrArg (fun a : ℕ => 2^a) h) i)
        (Fin.cast (congrArg (fun a : ℕ => 2^a) h) j) = run u i j := by subst m; rfl

theorem rebracket (i : Fin (2^p)) (b : Fin (2^l)) (z : Fin (2^w)) :
    pairBasis p (l+w) (i,pairBasis l w (b,z)) =
      Fin.cast (congrArg (fun a : ℕ => 2^a) (Nat.add_assoc p l w))
        (pairBasis (p+l) w (pairBasis p l (i,b),z)) := by
  apply Fin.ext
  simp only [Fin.val_cast,pair_val,pow_add]
  ring

theorem zero_coord (p w : ℕ) :
    coord p w (0,0,0) = 0 := by
  apply Fin.ext
  change 0 + 2^w * 0 + 2^p*2^w*0 = 0
  simp

structure Flat (p : ℕ) where
  extra : ℕ
  word : Steps (p+extra)

namespace Flat

def empty (p : ℕ) : Flat p := ⟨0,[]⟩

def prepend (C : Circuit (p+w+2)) (U : Flat p) : Flat p :=
  ⟨U.extra+(p+w+2),move (Nat.add_assoc p U.extra (p+w+2)) (link p U.extra w C.word U.word)⟩

theorem prepend_raw (C : Circuit (p+w+2)) (U : Flat p) :
    (prepend C U).word.map rawStep =
      (slot p U.extra w C.word).map rawStep ++ U.word.map rawStep := by
  simp only [prepend,move_raw,link,List.map_append,padWord,List.map_map,Function.comp_def,padStep_raw]

noncomputable def K (U : Flat p) (b : Fin (2^U.extra)) := kraus p U.extra U.word b

theorem prepend_operator (C : Circuit (p+w+2)) (U : Flat p)
    (b : Fin (2^U.extra)) (a : Fin 4) (s : Fin (2^p)) (j : Fin (2^w)) :
    (prepend C U).K (pairBasis U.extra (p+w+2) (b,coord p w (a,s,j))) =
      if s = 0 then U.K b * outcome C a j else 0 := by
  ext i k : 1
  change run (move (Nat.add_assoc p U.extra (p+w+2)) (link p U.extra w C.word U.word))
    (pairBasis p _ (i,pairBasis U.extra _ (b,coord p w (a,s,j))))
    (pairBasis p (U.extra+(p+w+2)) (k,0)) = _
  rw [← pair_zero U.extra (p+w+2),rebracket,rebracket,move_entry]
  rw [← zero_coord p w]
  have e := link_entry C U.word i k b a s j
  split <;> rename_i h <;> simpa only [h,ite_true,ite_false,Matrix.zero_apply,K,frame] using e

end Flat
end OwfCommit.PrintedCircuit
