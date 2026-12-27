import OwfCommit.Recording.TrialWires.Nested
import OwfCommit.Recording.TrialWires.Wires

/-! Disjoint spectator assignments for the two physical trial words. -/
namespace OwfCommit.TrialWireNested

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open InstrumentDilation (blank workspace)
open TrialWireLayout (slot slot_coord raw)
open HeavyWorkspaceSender (Layout instrument)
open TrialWireWires (Places)
open TrialWireExtend (wide wide_entry)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [Fintype X] [Fintype Y] {p d j k : ℕ}
def leading (q k : ℕ) : Fin q ↪ Fin (q+(k+2)) where
  toFun := Fin.castAdd (k+2)
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (q+(k+2)) => i.val) h)

theorem end_or_start (a : Fin (p+k+2)) :
    (∃ i, a = startWire p k i) ∨ ∃ i, a = endWire p k i := by
  by_cases h : a.val < p
  · exact .inl ⟨⟨a.val,h⟩,Fin.ext rfl⟩
  · right
    refine ⟨⟨a.val-p,by omega⟩,?_⟩
    apply Fin.ext
    change a.val = p+(a.val-p)
    omega

def cross (p j k : ℕ) : Fin (p+k+2) ↪ Fin (p+j+2+(k+2)) where
  toFun i := ⟨if i.val < p then i.val else i.val+(j+2),by split <;> omega⟩
  inj' := by
    intro a b h
    have hh := congrArg Fin.val h
    dsimp only at hh
    apply Fin.ext
    split_ifs at hh <;> omega

theorem cross_start (i : Fin p) :
    cross p j k (startWire p k i) = Fin.castAdd (k+2) (startWire p j i) := by
  apply Fin.ext
  change (if i.val < p then i.val else i.val+(j+2)) = i.val
  exact ite_eq_left i.isLt

theorem cross_end (i : Fin (k+2)) :
    cross p j k (endWire p k i) = Fin.natAdd (p+j+2) i := by
  apply Fin.ext
  change (if p+i.val < p then p+i.val else p+i.val+(j+2)) = p+j+2+i.val
  split <;> omega

variable (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)

theorem first :
    Places (outer J E) (slot J dim t) (both J E dim t u) (leading (p+j+2) k) := by
  constructor
  · intro x y
    change (basis _).symm (both J E dim t u (finProdFinEquiv (x,y))) ∘ _ = _
    rw [layout]
    funext a
    exact Fin.append_left _ _ _
  · intro x z y l hl
    change (basis _).symm (both J E dim t u (finProdFinEquiv (x,y))) l =
      (basis _).symm (both J E dim t u (finProdFinEquiv (z,y))) l
    rw [layout,layout]
    revert hl
    refine Fin.addCases (fun a => ?_) (fun v => ?_) l
    · intro h
      exact (h ⟨a,rfl⟩).elim
    · intro _
      rw [Fin.append_right,Fin.append_right]

theorem second :
    Places (wide (inner J) E) (slot E dim u) (both J E dim t u) (cross p j k) := by
  constructor
  · intro x z
    obtain ⟨⟨i,y⟩,rfl⟩ := finProdFinEquiv.surjective x
    rw [wide_entry]
    change (basis _).symm (both J E dim t u
      (finProdFinEquiv (finProdFinEquiv (i,z),y))) ∘ _ = _
    rw [layout]
    funext a
    rw [Function.comp_apply]
    rcases end_or_start a with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · rw [cross_start,Fin.append_left,head,head]
    · rw [cross_end,Fin.append_right,suffix]
  · intro x x' z l hl
    obtain ⟨⟨i,y⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨i',y'⟩,rfl⟩ := finProdFinEquiv.surjective x'
    rw [wide_entry,wide_entry]
    change (basis _).symm (both J E dim t u (finProdFinEquiv (finProdFinEquiv (i,z),y))) l =
      (basis _).symm (both J E dim t u (finProdFinEquiv (finProdFinEquiv (i',z),y'))) l
    rw [layout,layout]
    revert hl
    refine Fin.addCases (fun a => ?_) (fun v => ?_) l
    · intro h
      rcases end_or_start a with ⟨v,rfl⟩ | ⟨v,rfl⟩
      · exact (h ⟨_,cross_start v⟩).elim
      · rw [Fin.append_left,Fin.append_left,suffix,suffix]
    · intro h
      exact (h ⟨_,cross_end v⟩).elim

end
end OwfCommit.TrialWireNested
