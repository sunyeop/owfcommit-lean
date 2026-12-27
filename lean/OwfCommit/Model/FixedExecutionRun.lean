import OwfCommit.Recording.Coverage.MarkedMass

/-! Postponing an absorbing public rejection until verification preserves the two opening scores separately. -/
namespace OwfCommit.FixedExecutionRun

open NativeSenderOpening PrefixExecution
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (A : Circuit) (P : BitProtocol) (n : ℕ) (R : PublicStop.Rule)

/-- All unsuccessful histories are sent to the single absorbing outcome.
The receiver tape and the quantum state of every live history are unchanged. -/
def keep : Option (Position A P n) → Option (Position A P n)
  | none => none
  | some p => if R.valid n p.transcript then some p else none

theorem reply_keep (p : Position A P n) :
    keep A P n R ∘ reply A P n (fun _ => true) p = reply A P n (R.valid n) p := by
  funext o
  rcases o with _ | ⟨m,c,ρ⟩
  · rfl
  · simp [Function.comp_apply,reply,keep]

theorem rejected (p : Position A P n) (bad : R.valid n p.transcript = false) :
    reply A P n (R.valid n) p = fun _ => none := by
  funext o
  rcases o with _ | ⟨m,c,ρ⟩
  · rfl
  · simp [reply,exchange,R.valid_snoc,bad]

theorem transition (j : ℕ) (o : Option (Position A P n)) :
    ((process A P n (fun _ => true)).advance j o).map (keep A P n R) =
      (process A P n (R.valid n)).advance j (keep A P n R o) := by
  rcases o with _ | p
  · simp [Process.advance,keep,PMF.pure_map]
  · change (((A.send j p.transcript p.control).run p.state).map
        (reply A P n (fun _ => true) p)).map _ = _
    rw [PMF.map_comp,reply_keep]
    cases h : R.valid n p.transcript with
    | false =>
      rw [rejected A P n R p h]
      simp only [keep,h,Bool.false_eq_true,ite_false,Process.advance]
      exact PMF.map_const ((A.send j p.transcript p.control).run p.state) none
    | true => simp [keep,h,Process.advance,process]

/-- Equality of the stopped law with the pushforward of the full law at
every round, including mass lost at earlier public failures. -/
theorem run_map (j : ℕ) :
    (process A P n (R.valid n)).run j =
      ((process A P n (fun _ => true)).run j).map (keep A P n R) := by
  induction j with
  | zero =>
    simp only [Process.run,process,PMF.map_comp]
    rfl
  | succ j ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    congr 1
    funext o
    exact (transition A P n R j o).symm

variable (reject : ∀ t, R.valid n t = false → ∀ b w, P.verify n t b w = false)

theorem abort_zero (b : Bool) :
    OpeningMixture.score (endTest A P n none) P n b = 0 := by
  have noEffect : (endTest A P n none).effect = 0 := rfl
  simp [OpeningMixture.score,noEffect]

include reject in
theorem end_score (o : Option (Position A P n)) (b : Bool) :
    OpeningMixture.score (endTest A P n (keep A P n R o)) P n b =
      OpeningMixture.score (endTest A P n o) P n b := by
  rcases o with _ | p
  · rfl
  cases h : R.valid n p.transcript with
  | true => simp [keep,h]
  | false =>
    have vanishes : (localTest A P n p).challengeState P n b = 0 := by
      ext i j
      simp [OpeningTest.challengeState,localTest,reject p.transcript h]
    have abort : keep A P n R (some p) = none := by simp [keep,h]
    rw [abort,abort_zero,endTest,OpeningMixture.score,vanishes]
    simp

include reject in
theorem score (b : Bool) :
    OpeningMixture.score (test A P n (R.valid n)) P n b =
      OpeningMixture.score (test A P n (fun _ => true)) P n b := by
  rw [score_test,score_test]
  change MarkedMass.mean (run A P n (R.valid n)) (index A P n (R.valid n))
      (fun o => OpeningMixture.score (endTest A P n o) P n b) =
    MarkedMass.mean (run A P n (fun _ => true)) (index A P n (fun _ => true))
      (fun o => OpeningMixture.score (endTest A P n o) P n b)
  rw [MarkedMass.mean_map _ (index A P n (fun _ => true)) _ (run_map A P n R (P.rounds n))]
  simp only [end_score A P n R reject]

include reject in
theorem gap :
    (test A P n (R.valid n)).signedGap P n =
      (test A P n (fun _ => true)).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [score A P n R reject false,score A P n R reject true]
  rfl

end

end OwfCommit.FixedExecutionRun
