import OwfCommit.Circuits.Participants.Verifier

/-!
# Erasing the capacity of a verifier's reply alphabet

The continuation sees either an abort or a message. Two controllers may
assign different types to the finite alphabets containing those messages.
Sum over the physical measurement outcomes first. This avoids matching
the unused alphabet entries or assuming equal capacity bounds.
-/
namespace OwfCommit.CircuitAlphabet

open ClassicalInteraction InstrumentComposition ProverInstruments
open CircuitModel AdaptiveVerifierQuery
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

open private OwfCommit.ActiveVerifier.then_pure from OwfCommit.Arguments.Verifiers.ActiveVerifier

structure Agree (A B : Interface) : Prop where
  load : ∀ q : Query, A.load q.round.size q.round.d q.encode =
    B.load q.round.size q.round.d q.encode
  measure : ∀ (q : Query) (W : Port q.round.d),
    A.load q.round.size q.round.d q.encode = some W →
    (A.retime q.round.size).measure q W = (B.retime q.round.size).measure q W

abbrev Reply (A : Interface) (q : Query) :=
  Option (↥((A.retime q.round.size).messages q.round.n))

def erase {m : Finset Message} (a : Option (↥m)) : Option Message :=
  a.map Subtype.val

variable {Ω : Type} [Fintype Ω] {d r : ℕ}

theorem post_then {ι : Type} [Fintype ι] (S : Action Message d)
    (f : Fin S.outcomes → ι) (I : ι → Instrument Ω d) (z : Ω) (ρ : JointOperator d r) :
    (thenBranch (Interface.post S f) I).branch z ρ =
      ∑ i, (I (f i)).branch z (S.instrument.branch i ρ) := by
  simp only [Interface.post,thenBranch_branch,branch_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← thenBranch_branch,OwfCommit.ActiveVerifier.then_pure]

theorem label_erase (A : Interface) (q : Query) (W : Port q.round.d)
    (i : Fin (A.measure q W).outcomes) :
    erase (A.labelReply q W i) = ((A.measure q W).report i).map Prod.fst := by
  unfold Interface.labelReply
  split <;> simp [erase, *]

private theorem post_congr {m n : Finset Message} {S T : Action Message d} (same : S = T)
    (f : Fin S.outcomes → Option (↥m)) (g : Fin T.outcomes → Option (↥n))
    (left : ∀ i, erase (f i) = (S.report i).map Prod.fst)
    (right : ∀ i, erase (g i) = (T.report i).map Prod.fst)
    (I : Option (↥m) → Instrument Ω d) (K : Option (↥n) → Instrument Ω d)
    (z : Ω) (ρ : JointOperator d r)
    (step : ∀ a b, erase a = erase b → ∀ σ : JointOperator d r,
      (I a).branch z σ = (K b).branch z σ) :
    (thenBranch (Interface.post S f) I).branch z ρ =
      (thenBranch (Interface.post T g) K).branch z ρ := by
  subst T
  rw [post_then,post_then]
  exact Finset.sum_congr rfl fun i _ => step _ _ ((left i).trans (right i).symm) _

namespace Agree

variable {A B : Interface} (H : Agree A B)
include H

theorem retimed (q : Query) :
    (A.retime q.round.size).load q.round.n q.round.d q.encode =
      (B.retime q.round.size).load q.round.n q.round.d q.encode := H.load q

theorem terminal (q : Query) :
    (A.retime q.round.size).terminal q = (B.retime q.round.size).terminal q := by
  unfold Interface.terminal
  rw [H.retimed q]

theorem challenge (q : Query) :
    (A.retime q.round.size).challenge q = (B.retime q.round.size).challenge q := by
  unfold Interface.challenge
  rw [← H.retimed q]
  cases e : (A.retime q.round.size).load q.round.n q.round.d q.encode with
  | none => rfl
  | some W =>
    exact congrArg (fun S : Action Message q.round.d =>
      Interface.post S (AdaptiveVerifierProgram.challengeBit ∘ S.report)) (H.measure q W e)

theorem reply (q : Query) (I : Reply A q → Instrument Ω q.round.d)
    (K : Reply B q → Instrument Ω q.round.d) (z : Ω) (ρ : JointOperator q.round.d r)
    (step : ∀ a b, erase a = erase b → ∀ σ : JointOperator q.round.d r,
      (I a).branch z σ = (K b).branch z σ) :
    (thenBranch ((A.retime q.round.size).reply q) I).branch z ρ =
      (thenBranch ((B.retime q.round.size).reply q) K).branch z ρ := by
  unfold Interface.reply
  rw [← H.retimed q]
  cases e : (A.retime q.round.size).load q.round.n q.round.d q.encode with
  | none =>
    rw [OwfCommit.ActiveVerifier.then_pure,OwfCommit.ActiveVerifier.then_pure]
    exact step none none rfl ρ
  | some W =>
    exact post_congr (H.measure q W e) _ _
      (label_erase _ q W) (label_erase _ q W) I K z ρ step

end Agree
end
end OwfCommit.CircuitAlphabet
