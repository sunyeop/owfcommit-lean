import OwfCommit.Circuits.Adaptive.SenderCongr

/-!
# Replacing a sender only on reached positions

Each comparison uses the original experiment's receiver tape, transcript,
classical control and surviving quantum state. The replacement must agree
at positive-probability positions before the public deadline. Terminal
operations are compared only at reached final positions. Failure remains
an absorbing outcome and contributes its full probability.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open NativeSenderOpening PrefixExecution ProverInstruments
open ClassicalInteraction (Instrument)
open AdaptiveSender (build)
open CircuitModel.BitPrefix (law retain)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000
set_option maxRecDepth 2800

private theorem bind_live {X Y : Type*} (μ : PMF X) {f g : X → PMF Y}
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  rw [← PMF.bindOnSupport_eq_bind μ f,← PMF.bindOnSupport_eq_bind μ g]
  congr 1
  exact funext fun x => funext (h x)

private theorem map_live {X Y : Type*} (μ : PMF X) {f g : X → Y}
    (h : ∀ x ∈ μ.support, f x = g x) : μ.map f = μ.map g := by
  rw [← PMF.bind_pure_comp,← PMF.bind_pure_comp]
  apply bind_live
  intro x hx
  exact congrArg PMF.pure (h x hx)

/-- Reached-state agreement on the original sender suffices. The label
comparison retains every basis index at each reached opening position. -/
theorem live_congr (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
    {d : ℕ} {initial initial' : State d}
    {send send' : ℕ → Transcript → Message → Action Message d}
    {prepare prepare' : Transcript → Message → OutputChannel.Channel d d}
    {label label' : Transcript → Message → ℕ → Bool × Message}
    {read read' : Transcript → Message → Instrument Bool d}
    (initEq : initial = initial')
    (sendEq : ∀ j, j < P.rounds n →
      ∀ p : Position (build initial send prepare label read) P n,
      Reached (build initial send prepare label read) P n live j p →
      (send j p.transcript p.control).run p.state = (send' j p.transcript p.control).run p.state)
    (prepareEq : ∀ p : Position (build initial send prepare label read) P n,
      Reached (build initial send prepare label read) P n live (P.rounds n) p →
      (prepare p.transcript p.control).apply p.state.density =
        (prepare' p.transcript p.control).apply p.state.density)
    (labelEq : ∀ p : Position (build initial send prepare label read) P n,
      Reached (build initial send prepare label read) P n live (P.rounds n) p →
      ∀ i, i < d → label p.transcript p.control i = label' p.transcript p.control i)
    (readEq : ∀ p : Position (build initial send prepare label read) P n,
      Reached (build initial send prepare label read) P n live (P.rounds n) p →
      readEffect (read p.transcript p.control) true =
        readEffect (read' p.transcript p.control) true) :
    law (build initial send prepare label read) P n live =
      law (build initial' send' prepare' label' read') P n live ∧
    ∀ b, OpeningMixture.score (test (build initial send prepare label read) P n live) P n b =
      OpeningMixture.score (test (build initial' send' prepare' label' read') P n live) P n b := by
  subst initial'
  let A := build initial send prepare label read
  let B := build initial send' prepare' label' read'
  let move (p : Position A P n) : Position B P n := ⟨p.tape,p.transcript,p.control,p.state⟩
  have replies (p : Position A P n) :
      Option.map move ∘ reply A P n live p = reply B P n live (move p) := by
    funext o
    rcases o with _ | ⟨m,c,ρ⟩
    · rfl
    · simp only [Function.comp_apply,reply,exchange,move]
      split <;> rfl
  have runEq (j : ℕ) (hj : j ≤ P.rounds n) :
      (process B P n live).run j =
        ((process A P n live).run j).map (Option.map move) := by
    induction j with
    | zero =>
      simp only [Process.run,process,PMF.map_comp]
      rfl
    | succ j ih =>
      rw [Process.run,Process.run,ih (Nat.le_of_succ_le hj),PMF.bind_map,PMF.map_bind]
      apply bind_live
      rintro (_|p) hit
      · simp [Process.advance,PMF.pure_map]
      · have reached := (reached_iff_support A P n live j p).mpr hit
        change ((send' j p.transcript p.control).run p.state).map
            (reply B P n live (move p)) =
          (((send j p.transcript p.control).run p.state).map (reply A P n live p)).map _
        rw [PMF.map_comp,replies,sendEq j hj p reached]
  have full : run B P n live = (run A P n live).map (Option.map move) :=
    runEq _ le_rfl
  have tests (p : Position A P n) (hit : some p ∈ (run A P n live).support) :
      localTest B P n (move p) = localTest A P n p := by
    have reached := (reached_iff_support A P n live (P.rounds n) p).mpr hit
    dsimp only [localTest,move,A,B,build]
    congr 1
    · funext i
      exact congrArg Prod.fst (labelEq p reached i.val i.isLt).symm
    · funext i
      exact congrArg Prod.snd (labelEq p reached i.val i.isLt).symm
    · exact (prepareEq p reached).symm
    · exact (readEq p reached).symm
  change law A P n live = law B P n live ∧ ∀ b,
    OpeningMixture.score (test A P n live) P n b =
      OpeningMixture.score (test B P n live) P n b
  constructor
  · unfold law
    rw [full,PMF.map_comp]
    apply map_live
    rintro (_|p) hit
    · rfl
    · change some (retain A P n p) = some (retain B P n (move p))
      unfold retain
      rw [tests p hit]
      rfl
  · intro b
    have terminal (o : Option (Position A P n)) (hit : o ∈ (run A P n live).support) :
        endTest B P n (o.map move) = endTest A P n o := by
      rcases o with _ | p
      · rfl
      · exact tests p hit
    rw [score_test,score_test]
    change MarkedMass.mean _ (index A P n live)
        (fun o => OpeningMixture.score (endTest A P n o) P n b) =
      MarkedMass.mean _ (index B P n live)
        (fun o => OpeningMixture.score (endTest B P n o) P n b)
    rw [MarkedMass.mean_map _ (index A P n live) _ full]
    unfold MarkedMass.mean
    apply Finset.sum_congr rfl
    intro i _
    simp only [terminal _ (index A P n live i).property]

end
end OwfCommit.PrintedCircuit.Static.Window
