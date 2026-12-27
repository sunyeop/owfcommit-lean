import OwfCommit.Recording.Concentration.Law
import OwfCommit.Recording.ResponseSampler.Embed
import OwfCommit.Recording.HeavySources.CollisionProgram

/-! Observable form of the guarded recording actions. Eliminating a classical
readout applies to every continuation operator, including those testing the
private quantum register. -/
namespace OwfCommit.RecorderControllerAction
open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open HeavyParentInstrument EffectBound ResponseSamplerEmbed
open PreKeyRecorder SourceAbort
open RecorderInstrument RecorderMarginals SourceRootReadout
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {X Y Z L : Type} {d : ℕ}

def project (get : Z → L) (a : Action Z d) : Program (Option L) d :=
  route (Program.send a) (Option.map fun y => get y.2)

theorem idle_pull (get : Z → L) (z : Z) (E : Option L → Operator d) :
    pull (project get (idle z)) E = E (some (get z)) := by
  change (∑ _ : Fin 1, ∑ _ : Fin 1, (1 : Operator d)ᴴ * E (some (get z)) * 1) = _
  simp

variable [Fintype X] [Fintype Y]

def act (K : Instrument X d) (E : X → Operator d) : Operator d :=
  ∑ x, ∑ j, (K.kraus x j)ᴴ * E x * K.kraus x j

theorem capture_pull (get : Z → L) (K : Instrument X d) (save : X → Z)
    (E : Option L → Operator d) :
    pull (project get (captureAction K save)) E = act K (fun y => E (some (get (save y)))) := by
  let u := (Fintype.equivFin X).symm
  exact u.sum_comp (fun y => ∑ j, (K.kraus y j)ᴴ * E (some (get (save y))) * K.kraus y j)

theorem guarded_pull (get : Z → L) (K : Instrument X d) (guard : X → Bool) (save : X → Z)
    (E : Option L → Operator d) :
    pull (project get (guardedAction K guard save)) E =
      act K (fun y => E (if guard y then some (get (save y)) else none)) := by
  let u := (Fintype.equivFin X).symm
  refine Eq.trans ?_ (u.sum_comp (fun y => ∑ j, (K.kraus y j)ᴴ *
    E (if guard y then some (get (save y)) else none) * K.kraus y j))
  apply Finset.sum_congr rfl
  intro i _
  have he : (project get (guardedAction K guard save)).report i =
      (if guard (u i) then some (get (save (u i))) else none) := by
    change (if guard (u i) then some (([] : Message),save (u i)) else none).map
      (fun y => get y.2) = _
    split <;> rfl
  rw [he]
  rfl

theorem trace_act (K : Instrument X d) (E : X → Operator d) (ρ : Operator d) :
    (act K E * ρ).trace =
      ∑ x, (E x * branchOperator K x ρ).trace :=
  pull_trace (⟨X,inferInstance,K,id⟩ : Program X d) E ρ

theorem readout_act (K : Instrument X d) (f : X → Y) (E : Y → Operator d) :
    act (readout K f) E = act K (fun x => E (f x)) := by
  ext i j : 1
  let ρ : Operator d := Matrix.single j i 1
  have ht : (act (readout K f) E * ρ).trace = (act K (fun x => E (f x)) * ρ).trace := by
    rw [trace_act,trace_act]
    simp only [EstimateConcentrationLaw.readout_op,Matrix.mul_sum,Matrix.trace_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_eq_single_of_mem (f x) (Finset.mem_univ _)]
    · rw [ite_eq_left rfl]
    · intro y _ ne
      simp [Ne.symm ne]
  simpa [ρ,Matrix.trace_mul_single] using ht

end
end OwfCommit.RecorderControllerAction
