import OwfCommit.Circuits.Participants.BitAgreement

/-!
# Operational congruence for equal-width senders

The two descriptions may use different outcome spaces and Kraus lists.
Move positions by retaining the receiver tape, transcript, classical
control and private quantum state. At the opening, only the prepared
state, the two labels on each basis vector and the final effect enter
the local test.
-/
namespace OwfCommit.AdaptiveSender

open NativeSenderOpening PrefixExecution ProverInstruments
open ClassicalInteraction (Instrument)
open CircuitModel.BitPrefix (law retain)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2300

def build {d : ℕ} (initial : State d)
    (send : ℕ → Transcript → Message → Action Message d)
    (prepare : Transcript → Message → OutputChannel.Channel d d)
    (label : Transcript → Message → ℕ → Bool × Message)
    (read : Transcript → Message → Instrument Bool d) : Circuit :=
  ⟨d,d,Message,[],initial,send,prepare,fun t c i => (label t c i.val).1,
    fun t c i => (label t c i.val).2,read⟩

/-- The full joint law, including abort, and both opening scores are
preserved for every public stopping rule. No condition is imposed on
the sender at indices outside the protocol's actual round count. -/
theorem congr (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
    {d : ℕ} {initial initial' : State d}
    {send send' : ℕ → Transcript → Message → Action Message d}
    {prepare prepare' : Transcript → Message → OutputChannel.Channel d d}
    {label label' : Transcript → Message → ℕ → Bool × Message}
    {read read' : Transcript → Message → Instrument Bool d}
    (initEq : initial = initial')
    (sendEq : ∀ j, j < P.rounds n → ∀ t c ρ,
      (send j t c).run ρ = (send' j t c).run ρ)
    (prepareEq : ∀ t c ρ, (prepare t c).apply ρ = (prepare' t c).apply ρ)
    (labelEq : ∀ t c i, i < d → label t c i = label' t c i)
    (readEq : ∀ t c, readEffect (read t c) true = readEffect (read' t c) true) :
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
  have step (j : ℕ) (hj : j < P.rounds n) (o : Option (Position A P n)) :
      ((process A P n live).advance j o).map (Option.map move) =
        (process B P n live).advance j (o.map move) := by
    rcases o with _ | p
    · simp [Process.advance,PMF.pure_map]
    · change (((send j p.transcript p.control).run p.state).map (reply A P n live p)).map _ =
        ((send' j p.transcript p.control).run p.state).map (reply B P n live (move p))
      rw [PMF.map_comp,replies,sendEq j hj]
  have runEq (j : ℕ) (hj : j ≤ P.rounds n) :
      (process B P n live).run j =
        ((process A P n live).run j).map (Option.map move) := by
    induction j with
    | zero =>
      simp only [Process.run,process,PMF.map_comp]
      rfl
    | succ j ih =>
      rw [Process.run,Process.run,ih (Nat.le_of_succ_le hj),PMF.bind_map,PMF.map_bind]
      congr 1
      funext o
      exact (step j hj o).symm
  have full : run B P n live = (run A P n live).map (Option.map move) :=
    runEq _ le_rfl
  have tests (p : Position A P n) : localTest B P n (move p) = localTest A P n p := by
    dsimp only [localTest,move,A,B,build]
    congr 1
    · funext i
      exact congrArg Prod.fst (labelEq _ _ i.val i.isLt).symm
    · funext i
      exact congrArg Prod.snd (labelEq _ _ i.val i.isLt).symm
    · exact (prepareEq _ _ _).symm
    · exact (readEq _ _).symm
  change law A P n live = law B P n live ∧ ∀ b,
    OpeningMixture.score (test A P n live) P n b =
      OpeningMixture.score (test B P n live) P n b
  constructor
  · unfold law
    rw [full,PMF.map_comp]
    congr 1
    funext o
    rcases o with _ | p
    · rfl
    · change some (retain A P n p) = some (retain B P n (move p))
      unfold retain
      rw [tests]
      rfl
  · intro b
    have terminal (o : Option (Position A P n)) :
        endTest B P n (o.map move) = endTest A P n o := by
      rcases o with _ | p
      · rfl
      · exact tests p
    rw [score_test,score_test]
    change MarkedMass.mean _ (index A P n live)
        (fun o => OpeningMixture.score (endTest A P n o) P n b) =
      MarkedMass.mean _ (index B P n live)
        (fun o => OpeningMixture.score (endTest B P n o) P n b)
    rw [MarkedMass.mean_map _ (index A P n live) _ full]
    simp only [terminal]

end
end OwfCommit.AdaptiveSender
