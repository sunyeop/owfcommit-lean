import OwfCommit.Circuits.Printing.JourneyBound

/-!
# Congruence on bounded graph transcripts

Only the first process supplies the message and control bounds.
Equality of transitions is required neither after an abort nor on a
transcript or control outside those bounds. Repeated steps retain the
entire private memory, with no assumptions on the state component.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Station.Journey

open GraphInteraction HamiltonianProtocol PrefixExecution SequentialSoundness
open NPCodecBounds (Fits)
open private OwfCommit.NPCodecBounds.exchange_count
  OwfCommit.NPCodecBounds.exchange_words
  OwfCommit.NPCodecBounds.exchange_preserves
  OwfCommit.NPCodecBounds.commit_invariant
  OwfCommit.NPCodecBounds.commit_preserves
  OwfCommit.NPCodecBounds.prefix_preserves from OwfCommit.Arguments.Provers.CodecBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
set_option maxRecDepth 2900

private theorem bind {X Y : Type} {p q : PMF X} {f g : X → PMF Y}
    (e : p = q) (h : ∀ x ∈ p.support, f x = g x) :
    p.bind f = q.bind g := by
  rw [← e,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  exact congrArg (PMF.bindOnSupport p) (funext fun x => funext (h x))

variable {σ : Type} {H : ℕ}

structure Local (P : BitProtocol) (n u : ℕ) (good : σ → Prop)
    (S T : GraphInteraction.Prover σ H) : Prop where
  reply : ∀ r t m, (P.reply n r t m).length ≤ u
  issued : ∀ j e a t s m y, some (m,y) ∈ (S.send j e a t s).support →
    m.length ≤ u ∧ good y
  finished : ∀ j a b s m y, some (m,y) ∈ (S.answer j a b s).support → good y
  send : ∀ (j : ℕ) (e : Edge H) (a : Commitments H) (t : Transcript) (s : σ), j < logSquaredRounds n → (∀ f, Narrow P n u (a f)) →
    Narrow P n u t → good s → S.send j e a t s = T.send j e a t s
  answer : ∀ (j : ℕ) (a : Commitments H) (b : Bool) (s : σ), j < logSquaredRounds n → (∀ f, Narrow P n u (a f)) →
    good s → S.answer j a b s = T.answer j a b s

namespace Local

variable {P : BitProtocol} {n u : ℕ} {good : σ → Prop} {S T : GraphInteraction.Prover σ H}
  (E : Local P n u good S T)

include E

theorem bits {j : ℕ} (lt : j < logSquaredRounds n) (e : Edge H) (a : Commitments H)
    (ok : ∀ f, Narrow P n u (a f)) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (s : σ) (small : t.length + k ≤ P.rounds n)
    (words : Fits u t) (active : good s) :
    S.bitRounds P n j e a r k t s = T.bitRounds P n j e a r k t s := by
  induction k generalizing t s with
  | zero => rfl
  | succ k ih =>
    rw [GraphInteraction.Prover.bitRounds,GraphInteraction.Prover.bitRounds]
    apply bind (E.send j e a t s lt ok ⟨by omega,words⟩ active)
    rintro (_ | ⟨m,y⟩) hit
    · rfl
    obtain ⟨len,valid⟩ := E.issued _ _ _ _ _ _ _ hit
    apply ih _ y _ _ valid
    · simp only [List.length_append,List.length_singleton]
      omega
    · intro p hp
      rcases List.mem_append.mp hp with old | last
      · exact words p old
      · rw [List.mem_singleton] at last
        subst p
        exact ⟨len,E.reply r t m⟩

private theorem fresh (j : ℕ) (e : Edge H) (a : Commitments H)
    (r : Bits (P.receiverCoins n)) (s : σ) (t : Transcript) (y : σ)
    (hit : some (t,y) ∈ (S.bitRounds P n j e a r (P.rounds n) [] s).support) :
    Narrow P n u t := by
  constructor
  · have h := OwfCommit.NPCodecBounds.exchange_count P n S j e a r _ [] t s y hit
    simpa only [List.length_nil,zero_add] using h.le
  · exact OwfCommit.NPCodecBounds.exchange_words P n S j e a r u
      (fun v z m y h => (E.issued j e a v z m y h).1)
      (fun v m _ _ => E.reply r v m) _ [] t s y (by simp [Fits]) hit

theorem edges {j : ℕ} (lt : j < logSquaredRounds n) (l : List (Edge H))
    (a : Commitments H) (s : σ) (ok : ∀ f, Narrow P n u (a f)) (active : good s) :
    S.commitEdges P n j l a s = T.commitEdges P n j l a s := by
  induction l generalizing a s with
  | nil => rfl
  | cons e es ih =>
    rw [GraphInteraction.Prover.commitEdges,GraphInteraction.Prover.commitEdges]
    apply bind rfl
    intro r _
    apply bind (E.bits lt e a ok r _ [] s (by simp) (by simp [Fits]) active)
    rintro (_ | ⟨t,y⟩) hit
    · rfl
    apply ih _ y
    · intro f
      by_cases eq : f = e
      · subst f
        rw [Function.update_self]
        exact E.fresh j e a r s t y hit
      · rw [Function.update_of_ne eq]
        exact ok _
    · exact OwfCommit.NPCodecBounds.exchange_preserves P n S good
        (fun _ _ _ _ _ _ _ _ h => (E.issued _ _ _ _ _ _ _ h).2) j e a r _ [] t s y active hit

theorem step (check : Commitments H → Bool → Message → Bool)
    {j : ℕ} (lt : j < logSquaredRounds n) (s : σ) (active : good s) :
    S.round P n check j s = T.round P n check j s := by
  rw [GraphInteraction.Prover.round,GraphInteraction.Prover.round]
  apply bind (E.edges lt (edgeOrder H) (fun _ => []) s (by simp [Narrow,Fits]) active)
  rintro (_ | ⟨t,y⟩) hit
  · rfl
  apply bind rfl
  intro b _
  have table : ∀ e, Narrow P n u (t e) :=
    OwfCommit.NPCodecBounds.commit_invariant P n S j (Narrow P n u)
      (E.fresh j) (edgeOrder H) (fun _ => []) t s y (by simp [Narrow,Fits]) hit
  have has : good y := OwfCommit.NPCodecBounds.commit_preserves P n S good
    (fun _ _ _ _ _ _ _ _ h => (E.issued _ _ _ _ _ _ _ h).2)
    j (edgeOrder H) (fun _ => []) t s y active hit
  rw [GraphInteraction.Prover.openRound,GraphInteraction.Prover.openRound,E.answer j t b y lt table has]

theorem run (check : Commitments H → Bool → Message → Bool)
    (s : σ) (active : good s) (k : ℕ) (bound : k ≤ logSquaredRounds n) :
    (S.process P n check (PMF.pure s)).run k = (T.process P n check (PMF.pure s)).run k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [Process.run,Process.run]
    apply bind (ih (Nat.le_of_succ_le bound))
    rintro (_ | y) hit
    · rfl
    exact E.step check bound y (OwfCommit.NPCodecBounds.prefix_preserves P n S good
      (fun _ _ _ _ _ _ _ _ h => (E.issued _ _ _ _ _ _ _ h).2)
      (fun _ _ _ _ _ _ _ h => E.finished _ _ _ _ _ _ h)
      check s active j y hit)

end Local
end
end OwfCommit.PrintedCircuit.Static.Window.Station.Journey
