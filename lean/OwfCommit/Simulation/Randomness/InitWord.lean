import OwfCommit.Circuits.Gates.PhysicalGateSupport
import OwfCommit.Simulation.VerifierInput.Walk

/-! A bounded physical word writes the public header with X gates and then
prepares the fair register with one Hadamard gate per bit. Out-of-range
requests emit no instruction. -/
namespace OwfCommit.SimulatorCoinsInitWord

open SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open PhysicalGateSupport (stepBlockCheck target blockCheck_low)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def putX (q b : ℕ) : Steps q :=
  if h : b < q then [stepOf (.x ⟨b,h⟩) false] else []

def putH (q b : ℕ) : Steps q :=
  if h : b < q then [stepOf (.h ⟨b,h⟩) false] else []

def write (q b : ℕ) (w : List Bool) : Steps q :=
  (List.finRange w.length).flatMap fun i => if w.get i then putX q (b+i.val) else []

def draw (q b c : ℕ) : Steps q :=
  (List.finRange c).flatMap fun i => putH q (b+i.val)

theorem write_cons (q b : ℕ) (x : Bool) (w : List Bool) :
    write q b (x::w) = (if x then putX q b else []) ++ write q (b+1) w := by
  change (List.finRange (w.length+1)).flatMap (fun i => if (x::w).get i then putX q (b+i.val) else []) = _
  rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map,write]
  apply congrArg (List.append (if x then putX q b else []))
  apply congrArg (fun f => (List.finRange w.length).flatMap f)
  funext i
  dsimp only [Function.comp_apply,Fin.val_succ]
  rw [show b+(i.val+1) = b+1+i.val by omega]
  rfl

theorem draw_succ (q b c : ℕ) :
    draw q b (c+1) = putH q b ++ draw q (b+1) c := by
  rw [draw,List.finRange_succ,List.flatMap_cons,List.flatMap_map,draw]
  apply congrArg (List.append (putH q b))
  apply congrArg (fun f => (List.finRange c).flatMap f)
  funext i
  dsimp only [Function.comp_apply,Fin.val_succ]
  rw [show b+(i.val+1) = b+1+i.val by omega]

variable {q b : ℕ}

theorem lowX (d : ℕ) (low : 2 ≤ b) :
    (putX q b).all (stepBlockCheck (d * 2^(q-2))) = true := by
  rw [putX]
  split
  · rename_i h
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    apply blockCheck_low (Local.x ⟨b,h⟩)
    intro i eq
    have : (⟨b,h⟩ : Fin q) = i := Option.some.inj eq
    subst i
    exact Nat.sub_le_sub_left low _
  · rfl

theorem lowH (d : ℕ) (low : 2 ≤ b) :
    (putH q b).all (stepBlockCheck (d * 2^(q-2))) = true := by
  rw [putH]
  split
  · rename_i h
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    apply blockCheck_low (Local.h ⟨b,h⟩)
    intro i eq
    have : (⟨b,h⟩ : Fin q) = i := Option.some.inj eq
    subst i
    exact Nat.sub_le_sub_left low _
  · rfl

theorem write_low (d : ℕ) (w : List Bool) (low : 2 ≤ b) :
    (write q b w).all (stepBlockCheck (d * 2^(q-2))) = true := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [write_cons,List.all_append,ih (by omega),Bool.and_true]
    cases x
    · rfl
    · exact lowX d low

theorem draw_low (d c : ℕ) (low : 2 ≤ b) :
    (draw q b c).all (stepBlockCheck (d * 2^(q-2))) = true := by
  induction c generalizing b with
  | zero => rfl
  | succ c ih =>
    rw [draw_succ,List.all_append,lowH d low,ih (by omega)]
    rfl

theorem write_length (w : List Bool) : (write q b w).length ≤ w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [write_cons,List.length_append,List.length_cons]
    have := ih (b := b+1)
    have bound : (if x then putX q b else []).length ≤ 1 := by
      unfold putX
      split_ifs <;> simp
    omega

theorem draw_length (c : ℕ) : (draw q b c).length ≤ c := by
  induction c generalizing b with
  | zero => rfl
  | succ c ih =>
    rw [draw_succ,List.length_append]
    have := ih (b := b+1)
    have bound : (putH q b).length ≤ 1 := by
      unfold putH
      split <;> simp
    omega

end OwfCommit.SimulatorCoinsInitWord
