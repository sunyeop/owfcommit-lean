import OwfCommit.Machines.ReversibleTransducerLogic

/-! Exact gates of a borrowed-bit toggle on up to four controls. -/
namespace OwfCommit.GateArithmeticBorrow

open FiniteGateSet SZKPhaseToggle FiniteFlagPhase
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {q : ℕ}

def lowered (g : Toggle (Fin q)) := (lowerToggle g).raw

def twice (u v : List Raw) : List Raw := u ++ v ++ u ++ v

def three (a b c t s : ℕ) :=
  twice [.toffoli a b s] [.toffoli s c t]

def four (a b c d t s : ℕ) :=
  twice (three a b c s t) [.toffoli s d t]

def gates (t s : ℕ) : List ℕ → List Raw
  | [] => [.x t]
  | [a] => [.cnot a t]
  | [a,b] => [.toffoli a b t]
  | [a,b,c] => three a b c t s
  | [a,b,c,d] => four a b c d t s
  | _ => []

theorem pair (a b t s : Fin q) (nd : [t,s,a,b].Nodup) :
    (borrowed [a,b] t s nd).map lowered = [.toffoli a.val b.val t.val] := by
  have sep : a ≠ b := by simpa using (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
  rw [borrowed,dite_eq_left (by simp : [a,b].length ≤ 2)]
  simp [lowered,lowerToggle,sep,Local.raw]

theorem divide (cs : List (Fin q)) (t s : Fin q) (nd : (t::s::cs).Nodup) (big : ¬ cs.length ≤ 2)
    (u v : List Raw)
    (left : ∀ h, (borrowed (cs.take (cs.length/2+1)) s t h).map lowered = u)
    (right : ∀ b h, (borrowed (s::cs.drop (cs.length/2+1)) t b h).map lowered = v) :
    (borrowed cs t s nd).map lowered = twice u v := by
  rw [borrowed,dite_eq_right big]
  dsimp only
  simp only [List.map_append,twice]
  congr 1
  · congr 1
    · congr 1
      · exact left _
      · exact right _ _
    · exact left _
  · exact right _ _

theorem triple (a b c t s : Fin q) (nd : [t,s,a,b,c].Nodup) :
    (borrowed [a,b,c] t s nd).map lowered = three a.val b.val c.val t.val s.val := by
  apply divide _ _ _ nd (by simp)
  · simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceDiv,List.take_succ_cons,List.take_zero]
    exact pair a b s t
  · simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceDiv,List.drop_succ_cons,List.drop_zero]
    exact fun k => pair s c t k

theorem quad (a b c d t s : Fin q) (nd : [t,s,a,b,c,d].Nodup) :
    (borrowed [a,b,c,d] t s nd).map lowered = four a.val b.val c.val d.val t.val s.val := by
  apply divide _ _ _ nd (by simp)
  · simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceDiv,List.take_succ_cons,List.take_zero]
    exact triple a b c s t
  · simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceDiv,List.drop_succ_cons,List.drop_zero]
    exact fun k => pair s d t k

theorem exact_gates (cs : List (Fin q)) (t s : Fin q)
    (nd : (t::s::cs).Nodup) (len : cs.length ≤ 4) :
    (borrowed cs t s nd).map lowered = gates t.val s.val (cs.map Fin.val) := by
  match cs with
  | [] => rw [borrowed,dite_eq_left (by simp : ([] : List (Fin q)).length ≤ 2)]; rfl
  | [a] => rw [borrowed,dite_eq_left (by simp : [a].length ≤ 2)]; rfl
  | [a,b] => exact pair a b t s nd
  | [a,b,c] => exact triple a b c t s nd
  | [a,b,c,d] => exact quad a b c d t s nd
  | _::_::_::_::_::_ => simp only [List.length_cons] at len; omega

end OwfCommit.GateArithmeticBorrow
