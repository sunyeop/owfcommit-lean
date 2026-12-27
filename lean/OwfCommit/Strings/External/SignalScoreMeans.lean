import OwfCommit.Strings.External.SignalPositionsBase
import OwfCommit.Strings.External.SessionGap

/-!
# Opening scores conditional on the sender's initial input

The public input is fixed while interchanging the fresh terminal length
draw and the prefix expectation. The two experiments use exactly the
same joint law of final transcript, control word and retained state.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Index indexWidth batch)
open LengthTail (Length choose)
open LengthSession (Arms Sample remaining entry mean_swap mean_sub)
open LengthAverage (mean)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open TerminalCircuitPaths (finite mean_bind)
open SharedOpening (blankState)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 2700

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)
  (s : Index U n)

def atLength (b : Bool) (i : Fin (U n)) (l : Length (U n) i.val) : ℝ :=
  scoreMean (batch P A n l.val (row A n s.val,blankState 0)) (entry P A arm n b i l)

/-- Move only the independent length tape. The remaining sessions retain
the private memory of the sampled live session. -/
theorem late_draw (b : Bool) (i : Fin (U n)) :
    scoreMean (sample P A n s i) (fun t =>
      scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n)))) (fun z =>
        let l := choose i z
        scoreMean (remaining P A n i l t) (entry P A arm n b i l))) =
    scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n))))
      (fun z => atLength P A arm n s b i (choose i z)) := by
  let f := fun (t : Sample P A n) (z : Bits (indexWidth (U n))) =>
    let l := choose i z
    scoreMean (remaining P A n i l t) (entry P A arm n b i l)
  have fin := sample_finite P A n s i
  refine (mean_swap _ _ fin (Set.toFinite _) f).trans ?_
  apply scoreMean_congr
  intro z _
  rw [atLength,batch_split]
  exact (mean_bind (sample P A n s i) (remaining P A n i (choose i z))
    (entry P A arm n b i (choose i z)) fin (fun _ => finite _ _ [] _)).symm

/-- Subtraction may be taken inside the position, length and retained
state averages. A padded position contributes zero to both scores. -/
theorem conditional_gap :
    mean (U n) (atLength P A arm n s false) - mean (U n) (atLength P A arm n s true) =
      mean (U n) (fun i l => scoreMean (batch P A n l.val (row A n s.val,blankState 0))
        (fun y => entry P A arm n false i l y - entry P A arm n true i l y)) := by
  unfold mean
  rw [mean_sub _ (Set.toFinite _)]
  apply scoreMean_congr
  intro j _
  by_cases h : j.val < U n
  · simp only [LengthAverage.row,dite_eq_left h]
    rw [mean_sub _ (Set.toFinite _)]
    apply scoreMean_congr
    intro z _
    exact mean_sub (batch P A n (choose ⟨j.val,h⟩ z).val (row A n s.val,blankState 0))
      (finite _ _ [] _) _ _
  · simp only [LengthAverage.row,dite_eq_right h,sub_self]

end
end OwfCommit.PublicLength
