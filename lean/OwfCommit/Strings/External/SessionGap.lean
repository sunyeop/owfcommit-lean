import OwfCommit.Strings.External.Session
import OwfCommit.Strings.External.AverageBase
import OwfCommit.Model.FixedExecution

/-!
# The physical signed gap averaged over positions and lengths

The two opening experiments use the same distribution on final rows
and retained states. Finite support permits subtraction inside all three
expectations. Padded choices give exactly zero for both experiments.
-/
namespace OwfCommit.LengthSession

open StringCommitment (Sender Uniform Public Generated Index batch initial)
open LengthTail (Length choose)
open LengthAverage (row mean)
open NPStreamGraphScore (scoreMean)
open TerminalCircuitPaths (finite)
open SharedOpening (blankState)
open SharedOpeningProgram (Hardware)
open FixedExecution (execution)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600

theorem mean_sub {X : Type} (μ : PMF X) (fin : μ.support.Finite) (f g : X → ℝ) :
    scoreMean μ f - scoreMean μ g = scoreMean μ (fun x => f x - g x) := by
  rw [mean_on μ fin,mean_on μ fin,mean_on μ fin,← Finset.sum_sub_distrib]
  simp only [mul_sub]

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)

theorem subtract_length (i : Fin (U n)) (l : Length (U n) i.val) :
    atLength P A arm n false i l - atLength P A arm n true i l =
      scoreMean (batch P A n l.val (initial,blankState 0))
        (fun y => entry P A arm n false i l y - entry P A arm n true i l y) :=
  mean_sub (batch P A n l.val (initial,blankState 0)) (finite _ _ [] _)
    (entry P A arm n false i l) (entry P A arm n true i l)

theorem subtract_position (j : Index U n) :
    average P A arm n false j - average P A arm n true j =
      row (U n) (fun i l => scoreMean (batch P A n l.val (initial,blankState 0))
        (fun y => entry P A arm n false i l y - entry P A arm n true i l y)) j := by
  by_cases h : j.val < U n
  · simp only [average,row,dite_eq_left h]
    rw [mean_sub _ (Set.toFinite _)]
    exact congrArg (scoreMean _) (funext fun z =>
      subtract_length P A arm n ⟨j.val,h⟩ (choose ⟨j.val,h⟩ z))
  · simp only [average,row,dite_eq_right h,sub_self]

theorem zero_score (h : U n = 0) (b : Bool) :
    scoreMean (StringCommitment.choose U n) (average P A arm n b) = 0 := by
  have e : average P A arm n b = fun _ => 0 :=
    funext fun i => average_invalid P A arm n b i (by omega)
  simp [e,scoreMean]

theorem compiled_gap {P : BitProtocol} {A : Sender U} (ok : Public P)
    (a : Uniform A) (M : Generated U) (arm : Arms A) (G : Generates A arm) :
    ∃ B : Hardware, ∀ n, (execution.openingTest P B n).signedGap P n =
      mean (U n) (fun i l => scoreMean (batch P A n l.val (initial,blankState 0))
        (fun y => entry P A arm n false i l y - entry P A arm n true i l y)) := by
  obtain ⟨B,k,_,works⟩ := compile ok a M arm G
  refine ⟨B,fun n => ?_⟩
  obtain ⟨seed,H⟩ := works n
  refine (actual_gap P A arm n B (k n) seed a H (ok.positive n)).trans ?_
  rw [mean_sub _ (Set.toFinite _)]
  exact congrArg (scoreMean (StringCommitment.choose U n)) (funext (subtract_position P A arm n))

end
end OwfCommit.LengthSession
