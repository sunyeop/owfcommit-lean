import OwfCommit.Recording.TrialWires.Valid
import OwfCommit.Recording.TrialWires.Copy

/-! Concrete addresses of the two ancillary registers, including
the required layout equalities for transferring each to the environment. -/
namespace OwfCommit.TrialWireSpans

open ClassicalInteraction FiniteGateSet TrialSubspace
open CoherentSimulationPad (zeros port port_basis)
open TrialWireReport (state)
open TrialWireCopy (eraseRun erased)
open TrialWireValid (live start size live_blank)
open TrialWireLayout (slot)
open TrialWireNested (Tag label both both_blank endWire startWire head suffix layout label_blank)
open InstrumentDilation (blank workspace)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {p j k d m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def front (p j k : ℕ) : Fin (j+2) ↪ Fin (p+j+2+(k+2)) where
  toFun i := Fin.castAdd (k+2) (endWire p j i)
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def back (p j k : ℕ) : Fin (k+2) ↪ Fin (p+j+2+(k+2)) where
  toFun := Fin.natAdd (p+j+2)
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem apart (i : Fin (j+2)) (z : Fin (k+2)) :
    front p j k i ≠ back p j k z := by
  intro eq
  have a : p+i.val = p+j+2+z.val := congrArg Fin.val eq
  omega

variable (J : Instrument X d) (E : Instrument Y d) (dim : 2^p = d)
    (t : Tag J j) (u : Tag E k)

theorem live_state (x : Fin (d * workspace J)) :
    state (live J dim t k x) = Fin.append (state (slot J dim t x)) (zeros (k+2)) := by
  change (basis _).symm (port (p := p+j+2) rfl (zeros (k+2)) (slot J dim t x)) = _
  rw [port_basis,Equiv.symm_apply_apply]
  rfl

theorem live_front (x : Fin (d * workspace J)) :
    state (live J dim t k x) ∘ front p j k = label J t (finProdFinEquiv.symm x).2 := by
  obtain ⟨⟨i,z⟩,rfl⟩ := finProdFinEquiv.surjective x
  funext a
  rw [Function.comp_apply,live_state,Equiv.symm_apply_apply]
  change Fin.append _ _ (Fin.castAdd _ (endWire p j a)) = _
  rw [Fin.append_left]
  exact suffix J dim t i z a

theorem full_front (x : Fin (d * workspace J)) (y : Fin (workspace E)) :
    state (both J E dim t u (finProdFinEquiv (x,y))) ∘ front p j k =
      label J t (finProdFinEquiv.symm x).2 := by
  rw [← live_front (k := k) J dim t x,live_state]
  funext i
  simp only [Function.comp_apply,state,layout,front,Function.Embedding.coeFn_mk,Fin.append_left]

theorem full_back (x : Fin (d * workspace J)) (y : Fin (workspace E)) :
    state (both J E dim t u (finProdFinEquiv (x,y))) ∘ back p j k = label E u y := by
  funext i
  simp only [Function.comp_apply,state,layout,back,Function.Embedding.coeFn_mk,Fin.append_right]

theorem resetE (bound : 2*(k+2) ≤ m) :
    Resets (live J dim t k) (both J E dim t u) (eraseRun (back p j k) bound) := by
  apply erased _ _ _ _ (label E u) (full_back J E dim t u)
  · intro i z
    rw [live_state]
    change Fin.append _ _ (Fin.natAdd _ z) = _
    rw [Fin.append_right]
    rfl
  · intro i y r off
    rw [live_state]
    unfold state
    rw [layout]
    revert off
    refine Fin.addCases (fun a _ => ?_) (fun a h => ?_) r
    · rw [Fin.append_left,Fin.append_left]
    · exact (h a rfl).elim

theorem resetJ (bound : 2*(j+2) ≤ m) :
    Resets (start dim j k) (live J dim t k) (eraseRun (front p j k) bound) := by
  apply erased _ _ _ _ (label J t)
  · intro i z
    rw [live_front,Equiv.symm_apply_apply]
  · intro i z
    rw [← live_blank J dim t]
    have h := congrFun (live_front (k := k) J dim t (finProdFinEquiv (i,blank J))) z
    rw [Equiv.symm_apply_apply,label_blank] at h
    exact h
  · intro i y r off
    rw [← live_blank J dim t,live_state,live_state]
    revert off
    refine Fin.addCases (fun a h => ?_) (fun a _ => ?_) r
    · rw [Fin.append_left,Fin.append_left]
      by_cases first : a.val < p
      · have e : a = startWire p j ⟨a.val,first⟩ := Fin.ext rfl
        rw [e]
        exact (head J dim t i y _).trans (head J dim t i (blank J) _).symm
      · have e : a = endWire p j ⟨a.val-p,by omega⟩ := Fin.ext
          (show a.val = p+(a.val-p) by omega)
        exact (h _ (congrArg (Fin.castAdd (k+2)) e)).elim
    · rw [Fin.append_right,Fin.append_right]

end
end OwfCommit.TrialWireSpans
