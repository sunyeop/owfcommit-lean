import OwfCommit.Recording.Controller.Action
import OwfCommit.Recording.ResponseSampler.Link

/-! Laws for compiling measurements followed by a classical report.
The operators testing a saved record may distinguish individual labels, even
when their projected classical tables agree. -/
namespace OwfCommit.RecorderControllerLink

open ClassicalInteraction Matrix ProverInstruments NativeSenderOpening
open HeavyParentInstrument EffectBound ResponseSamplerEmbed
open PreKeyRecorder SourceAbort RecorderControllerAction
open MeasuredProgramPlan ResponseSamplerLink ResponseSamplerLocal
open RecorderMarginals
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X Y Z L B : Type} {d D k t : ℕ} [Fintype X] [Fintype Y]
    {R S : ResponseSamplerLink.Relation d D}

def Match (R S : ResponseSamplerLink.Relation d D) (f : X → B)
    (P : Plan B D k) (t : ℕ) (K : Instrument X d) : Prop :=
  ∀ (U : X → Operator d) (V : B → Operator D),
    (∀ x, S (U x) (V (f x))) → R (act K U) (eval P t [] V)

theorem Match.read {f : X → B} {g : Y → B} {P : Plan B D k} {K : Instrument X d}
    (ok : Match R S f P t K) (u : X → Y) (hu : ∀ x, g (u x) = f x) :
    Match R S g P t (readout K u) := by
  intro U V h
  rw [readout_act]
  exact ok _ _ (fun x => by rw [← hu]; exact h _)

theorem idle_live (get : Z → L) (z : Z) (mono : ∀ A B, S A B → R A B) :
    Live R S (fun x : Message × Z => get x.2)
      (constant (k := k) (some (get z))) t (Program.send (idle z)) := by
  intro U V _ _ h
  rw [eval_constant]
  have aux : pull (Program.send (idle z) (d := d)) U = U (some ([],z)) := by
    change (∑ _ : Fin 1, ∑ _ : Fin 1, (1 : Operator d)ᴴ * U (some ([],z)) * 1) = _
    simp
  rw [aux]
  exact mono _ _ (h ([],z))

theorem capture_live {K : Instrument X d} {f : X → B} {P : Plan B D k}
    (get : Z → L) (save : X → Z) (out : B → L)
    (ok : Match R S f P t K) (hs : ∀ x, get (save x) = out (f x)) :
    Live R S (fun x : Message × Z => get x.2)
      (ResponseSamplerLocal.map P (fun y => some (out y))) t
      (Program.send (captureAction K save)) := by
  intro U V _ _ h
  rw [eval_map]
  let u := (Fintype.equivFin X).symm
  have aux : pull (Program.send (captureAction K save)) U =
      act K (fun y => U (some ([],save y))) :=
    u.sum_comp (fun y => ∑ j, (K.kraus y j)ᴴ * U (some ([],save y)) * K.kraus y j)
  rw [aux]
  apply ok
  intro x
  change S _ (V (some (out (f x))))
  rw [← hs]
  exact h ([],save x)

theorem guarded_live {K : Instrument X d} {g : X → Bool} {P : Plan Bool D k}
    (get : Z → L) (save : X → Z) (z : L)
    (ok : Match R S g P t K) (hs : ∀ x, get (save x) = z) (zero : S 0 0) :
    Live R S (fun x : Message × Z => get x.2)
      (ResponseSamplerLocal.map P (fun yes => if yes then some z else none)) t
      (Program.send (guardedAction K g save)) := by
  intro U V a b h
  rw [eval_map]
  let u := (Fintype.equivFin X).symm
  have aux : pull (Program.send (guardedAction K g save)) U =
      act K (fun y => U (if g y then some ([],save y) else none)) :=
    u.sum_comp (fun y => ∑ j, (K.kraus y j)ᴴ *
      U (if g y then some ([],save y) else none) * K.kraus y j)
  rw [aux]
  apply ok
  intro x
  simp only [Function.comp_apply]
  split
  · rw [← hs x]
    exact h ([],save x)
  · rw [a,b]
    exact zero

end
end OwfCommit.RecorderControllerLink
