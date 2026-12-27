import OwfCommit.Protocol.CompletedRows
import OwfCommit.Binding.WireRows

/-! Exact transition weights on completed phase-two wires after a selected
public first opening. All probabilities use the receiver's global history. -/
namespace OwfCommit.SecondWireRows
open ClassicalInteraction TwoPhaseReplay TwoPhaseCommitment NativeHonestTree SharedHiding
open NativeSubtreeHiding NativePhaseHiding ThresholdParameters FallbackCheckpoint WireRows
open scoped Classical BigOperators
noncomputable section

variable {messages : Finset Message} (Q : ReplyPolicy messages)

theorem wireMass_shift (p a w : Transcript) : wireMass (shiftPolicy Q p) a w = wireMass Q (p++a) w := by
  induction w generalizing a with
  | nil => rfl
  | cons ab w ih =>
    obtain ⟨x,y⟩ := ab
    simp only [wireMass, ih, List.append_assoc]
    rfl

variable {H : HonestOpening.Primitives} {t : TwoPhaseTape} {opened : FirstTree}

private theorem completed_follows {width : ℕ} (i : Bits width) {w : Transcript}
    (done : completedIndex H t opened w = some i) :
    Follows (fun v => (t.secondChecked H opened v).message) [] w := by
  unfold completedIndex at done
  split at done
  next valid =>
    cases run : NativeHonestTree.run t.secondTree.postorder [] w with
    | complete log =>
      apply (follows_iff _ _ _).2
      intro j hj
      simp only [TwoPhaseTape.secondChecked,valid,ite_true,List.nil_append]
      exact congrArg PhaseResult.message (SubtreeWire.authentic_prefix (authentic_iff_complete.mpr run) j hj)
    | send m => simp [Tree.completedRoot,completion,run] at done
    | abort => simp [Tree.completedRoot,completion,run] at done
  next => simp at done

theorem suffix_mass (p w : Transcript) (rounds width : ℕ) (i : Bits width)
    (H : HonestOpening.Primitives) (t : TwoPhaseTape) (opened : FirstTree) :
    let wp := weightedPrefix (shiftPolicy Q p) (fun v => (t.secondChecked H opened v).message) rounds []
    (∑ q, if (wp q).1 = w ∧ completedIndex H t opened (wp q).1 = some i then (wp q).2 else 0) =
      if w.length = rounds ∧ completedIndex H t opened w = some i then wireMass Q p w else 0 := by
  intro wp
  by_cases ok : completedIndex H t opened w = some i
  · have each q : (if (wp q).1 = w ∧ completedIndex H t opened (wp q).1 = some i then (wp q).2 else 0) =
        (if (wp q).1 = w then (wp q).2 else 0) := by by_cases eq : (wp q).1 = w <;> simp [eq,ok]
    simp_rw [each]
    have mass := path_mass (shiftPolicy Q p) (fun v => (t.secondChecked H opened v).message) rounds [] w
    simpa [wp,ok,completed_follows i ok,wireMass_shift] using mass
  · have off q : ¬ ((wp q).1 = w ∧ completedIndex H t opened (wp q).1 = some i) := fun h => ok (h.1 ▸ h.2)
    simp [off,ok]

end
end OwfCommit.SecondWireRows
