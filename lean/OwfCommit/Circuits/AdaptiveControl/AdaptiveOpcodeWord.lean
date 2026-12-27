import OwfCommit.Circuits.AdaptiveControl.AdaptiveOpcodeSlots
import OwfCommit.Circuits.Gates.OpcodeBoundaries

/-! The same fixed circuit executes every valid chronological gate list
of the given register and byte widths. The marker scan stops at the first
list terminator, leaving any subsequent serialized fields untouched. -/
namespace OwfCommit.AdaptiveOpcodeWord

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet GateStream
open OpcodeBoundaries (flags annotated)
open AdaptiveOpcodeSlots (flag source remaining)
open OpeningControlledGate (Word)
open AdaptiveInstructionLayer (sector)

set_option backward.isDefEq.respectTransparency false

def saved {m : ℕ} (bytes : Bits m) : Bits (m+m) :=
  Fin.append bytes (fun i => ((flags (List.ofFn bytes))[i.val]?).getD false)

theorem window {m : ℕ} (k : Fin m) (bytes : Bits m) :
    List.ofFn (saved bytes ∘ source k) = (List.ofFn bytes).drop (k.val+1) := by
  apply List.ext_getElem
  · simp [remaining]
  · intro i hi hj
    simp only [List.getElem_ofFn,Function.comp_apply,saved,source,Function.Embedding.coeFn_mk,
      Fin.append_left,List.getElem_drop]

@[simp] theorem marker {m : ℕ} (k : Fin m) (bytes : Bits m) :
    saved bytes (flag k) = ((flags (List.ofFn bytes))[k.val]?).getD false := by
  change Fin.append _ _ (Fin.natAdd m k) = _
  rw [Fin.append_right]

private def labels {q : ℕ} : Word q → List (Option (Step gates (2^q)))
  | [] => [none]
  | s::ops => some s :: (List.replicate (encodeStep (rawStep s)).length none ++ labels ops)

private theorem labels_map {q : ℕ} (ops : Word q) :
    (labels ops).map (Option.map rawStep) = annotated (ops.map rawStep) := by
  induction ops with
  | nil => rfl
  | cons s ops ih => simp [labels,annotated,ih]

private theorem labels_width {q : ℕ} (ops : Word q) : (labels ops).length = (encodeWord (ops.map rawStep)).length := by
  simpa using congrArg List.length (labels_map ops)

private theorem labels_filter {q : ℕ} (ops : Word q) : (labels ops).filterMap id = ops := by
  induction ops with
  | nil => rfl
  | cons s ops ih => simpa [labels,List.filterMap_append] using ih

private theorem saved_flags {q : ℕ} (ops : Word q) (suffix : Message) :
    flags (encodeWord (ops.map rawStep) ++ suffix) =
      (labels ops ++ List.replicate suffix.length none).map Option.isSome := by
  rw [OpcodeBoundaries.flags_annotated,← labels_map, List.map_append,List.map_replicate,List.map_map]
  simp [Function.comp_def]

noncomputable section

theorem executes {q m : ℕ} (ops : Word q) (bytes : Bits m) (suffix : Message)
    (encoded : List.ofFn bytes = encodeWord (ops.map rawStep) ++ suffix) :
    run (AdaptiveOpcodeSlots.word q m) * ProverResponseLaw.insert (sector q (saved bytes)) =
      ProverResponseLaw.insert (sector q (saved bytes)) * run ops := by
  let tags := labels ops ++ List.replicate suffix.length none
  have width : tags.length = m := by simpa only [tags,List.length_append,List.length_replicate,
    labels_width,List.length_ofFn] using (congrArg List.length encoded).symm
  let atSlot (k : Fin m) := tags[k.val]'(width.symm ▸ k.isLt)
  have table : (List.finRange m).map atSlot = tags := by
    apply List.ext_getElem
    · simp [width]
    · intro i h₁ h₂
      simp [atSlot]
  have recover : (List.finRange m).filterMap atSlot = ops := by
    rw [← show ((List.finRange m).map atSlot).filterMap id = (List.finRange m).filterMap atSlot from
      List.filterMap_map,table]
    simpa [tags,List.filterMap_append] using labels_filter ops
  have selected (k : Fin m) : saved bytes (flag k) = (atSlot k).isSome := by
    rw [marker,encoded,saved_flags]
    change ((tags.map Option.isSome)[k.val]?).getD false = _
    simp [List.getElem?_eq_getElem (show k.val < tags.length by simpa only [width] using k.isLt),atSlot]
  rw [← recover]
  apply AdaptiveOpcodeSlots.ordered
  · intro k hk
    simp [selected,hk]
  · intro k s hk
    refine ⟨by simp [selected,hk],?_⟩
    rw [window,encoded]
    have lookup : tags[k.val]? = some (some s) := by
      rw [List.getElem?_eq_getElem (width.symm ▸ k.isLt)]
      exact congrArg some hk
    have inside : k.val < (labels ops).length := by
      by_contra! past
      rw [show tags = _ from rfl,List.getElem?_append_right past] at lookup
      simp [List.getElem?_replicate] at lookup
    rw [show tags = _ from rfl,List.getElem?_append_left inside] at lookup
    have raw := congrArg (Option.map (Option.map rawStep)) lookup
    rw [← List.getElem?_map,labels_map] at raw
    exact OpcodeBoundaries.annotated_suffix _ _ _ _ raw

end
end OwfCommit.AdaptiveOpcodeWord
