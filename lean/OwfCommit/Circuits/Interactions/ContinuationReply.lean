import OwfCommit.Circuits.Interactions.ContinuationTerminal

/-!
# Replies with unequal message capacities

A single continuation on raw reports extends the two continuations
on typed replies. On the overlap of the alphabets their agreement
suffices. No comparison of capacities or of unobserved labels is needed.
-/
namespace OwfCommit.CircuitContinuation

open ClassicalInteraction InstrumentComposition ProverInstruments
open CircuitModel (Interface)
open AdaptiveVerifierQuery
open CircuitAlphabet (erase post_then)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2200

open private OwfCommit.ActiveVerifier.then_pure from OwfCommit.Arguments.Verifiers.ActiveVerifier

variable {d r : ℕ} {Ω : Type} [Fintype Ω] {m n : Finset Message}

section
variable (I : Option (↥m) → Instrument Ω d) (K : Option (↥n) → Instrument Ω d) (z : Ω)

private def extendReply (x : Option Message) (σ : JointOperator d r) : JointOperator d r :=
  match x with
  | none => (I none).branch z σ
  | some a =>
    if h : a ∈ m then (I (some ⟨a,h⟩)).branch z σ else
    if k : a ∈ n then (K (some ⟨a,k⟩)).branch z σ else 0

private theorem extend_zero (x : Option Message) :
    extendReply I K z x (0 : JointOperator d r) = 0 := by
  cases x with
  | none => exact branch_zero _ _
  | some a => simp only [extendReply]; split_ifs <;> simp

private theorem extend_left (a : Option (↥m)) (σ : JointOperator d r) :
    extendReply I K z (erase a) σ = (I a).branch z σ := by
  rcases a with _ | ⟨a,h⟩
  · rfl
  · simp [extendReply,erase,h]

private theorem extend_right (b : Option (↥n)) (σ : JointOperator d r)
    (step : ∀ a b, erase a = erase b → ∀ τ : JointOperator d r,
      (I a).branch z τ = (K b).branch z τ) :
    extendReply I K z (erase b) σ = (K b).branch z σ := by
  rcases b with _ | ⟨b,h⟩
  · exact step none none rfl _
  · by_cases h' : b ∈ m
    · simp only [erase,Option.map_some,extendReply,dite_eq_left h']
      exact step (some ⟨b,h'⟩) (some ⟨b,h⟩) rfl _
    · simp [extendReply,erase,h',h]

end

theorem Equivalent.reply {S T : Action Message d} (same : Equivalent S T)
    (f : Fin S.outcomes → Option (↥m)) (g : Fin T.outcomes → Option (↥n))
    (left : ∀ i, erase (f i) = (S.report i).map Prod.fst)
    (right : ∀ i, erase (g i) = (T.report i).map Prod.fst)
    (I : Option (↥m) → Instrument Ω d) (K : Option (↥n) → Instrument Ω d)
    (z : Ω) (ρ : JointOperator d r)
    (step : ∀ a b, erase a = erase b → ∀ σ : JointOperator d r,
      (I a).branch z σ = (K b).branch z σ) :
    (thenBranch (Interface.post S f) I).branch z ρ =
      (thenBranch (Interface.post T g) K).branch z ρ := by
  let F : After d r := fun a => extendReply I K z (a.map Prod.fst)
  rw [post_then,post_then]
  refine Eq.trans ?_ ((same F (fun _ => extend_zero I K z _) ρ).trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [← left,extend_left]
  · apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [← right]
    exact extend_right I K z _ _ step

theorem Matches.reply {V : Verifier} {B : Interface} (H : Matches V B)
    (q : Query) (I : V.Reply q → Instrument Ω q.round.d)
    (K : CircuitAlphabet.Reply B q → Instrument Ω q.round.d)
    (z : Ω) (ρ : JointOperator q.round.d r)
    (step : ∀ a b, erase a = erase b → ∀ σ : JointOperator q.round.d r,
      (I a).branch z σ = (K b).branch z σ) :
    (thenBranch (V.reply q) I).branch z ρ =
      (thenBranch ((B.retime q.round.size).reply q) K).branch z ρ := by
  unfold Interface.reply
  cases e : (B.retime q.round.size).load q.round.n q.round.d q.encode with
  | none =>
    have h : Equivalent (V.act q) (idle q.round.d) :=
      Equivalent.trans (H q) (Equivalent.of_eq (idle_eq B _ _ _ e))
    rw [OwfCommit.ActiveVerifier.then_pure]
    refine (Equivalent.reply h (V.labelReply q) (fun _ => none)
      (V.label_erase q) (fun _ => rfl) I K z ρ step).trans ?_
    rw [post_then]
    exact idle_follow (fun _ σ => (K none).branch z σ) ρ
  | some W =>
    exact Equivalent.reply (Equivalent.trans (H q) (Equivalent.of_eq (success B q W e))) _ _
      (V.label_erase q) (CircuitAlphabet.label_erase _ q W) I K z ρ step

end
end OwfCommit.CircuitContinuation
