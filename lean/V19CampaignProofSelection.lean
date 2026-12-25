import V19CampaignProofDraw
import V19RecordProofRetain

/-! Use a measured fair tape to choose a strategy. Padded outcomes abort. An extra logical tag may be inserted before the honest tail without allocating another register. -/
namespace OwfCommit.V19CampaignProofSelection

open ClassicalInteraction InteractiveHashing Matrix
open V19HeavyParentInstrument (Program)
open V19CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open V19ResponderProofEmbed (route pull_route pull_constant)
open V19ResponderProofLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open V19ResponderProofLink (Relation Live)
open V19FlowProofPlan (Plan Bounded eval)
open V19PropagateProof (pull pull_continueWith)
open scoped Classical
open V19ResponderProofLink (Final)
open V19UniformCollision (slotCoins fairBits)
open V19PendingSelection (decodePosition)
open V19MotionProof (ipull_sample ipull_pure)
open InstrumentComposition (sample)
open V19CampaignProofDraw
open V19MotionProof (restrict_sum)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β Y : Type} {d D k t s : ℕ} {R S : Relation d D}

variable {r : ℕ} (coin : Plan (Bits (Nat.clog 2 r)) D k)

def padded (U : Fin r → Plan (Option α) D k) :=
  bind (V19ResponderProofLocal.map coin (PermutationDecoder.binary _)) 1 fun i =>
    (decodePosition r i).elim (constant none) U

theorem padded_live (mix : Mixtures R) (zero : R 0 0) (fair : Fair coin)
    (U : Fin r → Plan (Option α) D k) (V : Fin r → Program (Option α) d)
    (ok : ∀ i, Live R S id (U i) t (V i)) :
    Live R S id (padded coin U) (1+t) (V19CHVStrategyCoins.choose V) := by
  unfold padded V19CHVStrategyCoins.choose
  apply (fair.slot mix).live
  intro i
  cases decodePosition r i with
  | none => exact V19ResponderProofLink.none_live zero
  | some j => exact ok j

theorem padded_bounded (fit : Bounded coin 1) (U : Fin r → Plan (Option α) D k)
    (ok : ∀ i, Bounded (U i) t) :
    Bounded (padded coin U) (1+t) := by
  unfold padded
  apply bounded_bind _ _ _ (bounded_map _ _ _ fit)
  intro i
  cases decodePosition r i with
  | none => exact bounded_constant _ _
  | some j => exact ok j

theorem choose_route (V : Fin r → Program (Option α) d) (g : α → β) (E : Option β → Operator d) :
    pull (V19CHVStrategyCoins.choose (fun i => route (V i) (Option.map g))) E =
      pull (V19CHVStrategyCoins.choose V) (E ∘ Option.map g) := by
  rw [V19CHVStrategyCoins.choose,V19CHVStrategyCoins.choose,pull_continueWith,pull_continueWith]
  apply congrArg (pull _)
  funext i
  cases decodePosition r i with
  | none => simp only [Option.elim_none,pull_constant,Function.comp_apply,Option.map_none]
  | some j => rfl

theorem append_live (mix : Mixtures R) (zero : R 0 0) (fair : Fair coin)
    (U : Fin r → Plan (Option α) D k) (V : Fin r → Program (Option α) d)
    (ok : ∀ i, Live R S id (U i) t (V i)) (g : α → β)
    {T : Relation d D} {Q : Option α → Plan (Option Y) D k}
    {W' : Option β → Program (Option Y) d}
    (abort : W' none = Program.pure none _) (miss : Q none = constant none)
    (last : ∀ a, Live S T id (Q (some a)) s (W' (some (g a)))) :
    Live R T id (bind (padded coin U) (1+t) Q) (1+t+s)
      ((V19CHVStrategyCoins.choose (fun i => route (V i) (Option.map g))).continueWith W') := by
  intro A B ha hb h
  rw [pull_continueWith,choose_route,eval_bind]
  apply padded_live coin mix zero fair U V ok
  · simp only [Function.comp_apply,Option.map_none,abort,pull_constant,ha]
  · rw [miss,eval_constant,hb]
  · exact fun x => last x A B ha hb h

theorem preserved {Z : Type} [Fintype Z] (J : Instrument Z d) (slots ref used : ℕ)
    (enc : Operator D →ₗ[ℂ] Operator d) :
    Mixtures (V19RecordProofRetain.relation J slots ref used enc) := by
  intro X _ μ A B h
  unfold V19RecordProofRetain.relation
  rw [map_sum]
  apply V19MotionProof.restrict_sum
  intro x
  have scal (a : ℝ) : enc (a • B x) = a • enc (B x) :=
    (enc.restrictScalars ℝ).map_smul a _
  rw [scal]
  exact (h x).smul _

end

end OwfCommit.V19CampaignProofSelection
