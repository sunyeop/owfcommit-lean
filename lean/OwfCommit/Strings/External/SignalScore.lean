import OwfCommit.Strings.External.SignalScoreMeans
import OwfCommit.Strings.External.SignalPositions
import OwfCommit.Strings.External.SignalCompile

/-!
# Physical opening scores with a public initial input

One initial draw supplies the sender's classical control before its
first call. For that same fixed input the controller tests a position
and later draws a length. Reassembling each final execution preserves
the transcript, retained quantum memory and the weights of the branches.
-/
namespace OwfCommit.PublicLength

open StringCommitment (Sender Uniform Public Generated Index indexWidth batch located
  terminalValue terminal_none terminal_mean)
open LengthTail (choose)
open LengthSession (Arms Generates Sample remaining entry after_eq mean_map mean_sub)
open LengthAverage (mean)
open NPStreamGraphScore (scoreMean scoreMean_congr)
open TerminalCircuitPaths (mean_bind)
open SharedOpening (blankState)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPhysical (circuit)
open SharedOpeningProgram (Hardware)
open FixedExecution (execution)
open OpeningMixture (score)
open NativeSenderOpening (test)
open private OwfCommit.NPApproximatePrefix.mean_pure from OwfCommit.Arguments.Provers.ApproximatePrefix
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 990000
set_option maxRecDepth 3200

variable {U : ℕ → ℕ} (P : BitProtocol) (A : Sender U) (arm : Arms A) (n : ℕ)
  (B : Hardware) (k : ℕ) (seed : Block (A.width n+k))
  (a : Uniform A) (H : Implements P A arm n B k seed)

local notation "L₀" => (fun _ : Transcript => true)

include a H in
theorem sample_score (s : Index U n) (b : Bool) (i : Fin (U n))
    (t : Sample P A n) (ht : t ∈ (sample P A n s i).support) :
    terminalValue (circuit B n ⟨A.width n+k,seed.word⟩) P n b (located P A n B k seed i t.1 t.2.1 t.2.2) =
      scoreMean (PMF.uniformOfFintype (Bits (indexWidth (U n)))) (fun z =>
        let l := choose i z
        scoreMean (remaining P A n i l t) (entry P A arm n b i l)) := by
  obtain ⟨hx,hy⟩ := sample_support P A n s i t ht
  let q := window P A n s a (P.rounds n) i t.1 t.2.1 t.2.2 hx hy
  exact (H.finish q t.2.2.2 b).trans (after_eq P A arm n a q t.2.2.2 b)

include a H in
theorem score_position (s : Index U n) (b : Bool) (i : Index U n) :
    scoreMean (onePosition P A n s B k seed (P.rounds n) i) (terminalValue (circuit B n ⟨A.width n+k,seed.word⟩) P n b) =
      LengthAverage.row (U n) (atLength P A arm n s b) i := by
  by_cases h : i.val < U n
  · let j : Fin (U n) := ⟨i.val,h⟩
    rw [position_eq P A n s B k seed i h,mean_map _ _ _ (sample_finite P A n s j),
      LengthAverage.row,dite_eq_left h]
    exact (scoreMean_congr _ _ _ (sample_score P A arm n B k seed a H s b j)).trans
      (late_draw P A arm n s b j)
  · rw [onePosition,dite_eq_right h,LengthAverage.row,dite_eq_right h]
    exact (OwfCommit.NPApproximatePrefix.mean_pure _ _).trans (terminal_none ..)

include a H in
theorem actual_score (pos : 0 < P.rounds n) (b : Bool) :
    score (test (SenderMachine.interpreter.circuit P B n) P n L₀) P n b =
      scoreMean (StringCommitment.choose U n) (fun s => mean (U n) (atLength P A arm n s b)) := by
  rw [ArgumentImplementationPhysical.actual,H.source,terminal_mean,NativeSenderOpening.run,
    positions_run P A n B k seed a H _ pos le_rfl,
    mean_bind _ _ _ (Set.toFinite _) (fun s => allPositions_finite P A n s B k seed (P.rounds n))]
  apply scoreMean_congr
  intro s _
  rw [allPositions,mean_bind _ _ _ (Set.toFinite _)
    (position_finite P A n s B k seed (P.rounds n))]
  exact congrArg (scoreMean (StringCommitment.choose U n))
    (funext (score_position P A arm n B k seed a H s b))

/-- One physical sender realizes the average over the initial input,
the position and the late length tape at every security parameter. -/
theorem compiled_gap {P : BitProtocol} {A : Sender U} (ok : Public P)
    (a : Uniform A) (M : Generated U) (arm : Arms A) (G : Generates A arm) :
    ∃ B : Hardware, ∀ n, (execution.openingTest P B n).signedGap P n =
      scoreMean (StringCommitment.choose U n) (fun s =>
        mean (U n) (fun i l => scoreMean (batch P A n l.val (row A n s.val,blankState 0))
          (fun y => entry P A arm n false i l y - entry P A arm n true i l y))) := by
  obtain ⟨B,k,_,works⟩ := compile ok a M arm G
  refine ⟨B,fun n => ?_⟩
  obtain ⟨seed,H⟩ := works n
  have scored := actual_score P A arm n B (k n) seed a H (ok.positive n)
  refine (congrArg₂ (· - ·) (scored false) (scored true)).trans ?_
  rw [mean_sub _ (Set.toFinite _)]
  exact congrArg (scoreMean (StringCommitment.choose U n)) (funext (conditional_gap P A arm n))

end
end OwfCommit.PublicLength
