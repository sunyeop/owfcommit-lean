import OwfCommit.Recording.Construction.Node
import OwfCommit.Recording.RepairOperations.Pull

/-! A measured random tape is valid at any point where the relation between the logical register and the physical register is closed under convex combinations. -/
namespace OwfCommit.RecorderConstructionDraw

open ClassicalInteraction InteractiveHashing Matrix
open HeavyParentInstrument (Program)
open CHVIdealStrategy (Node branch normal switchAt branch_zero branch_succ)
open ResponseSamplerEmbed (route pull_route pull_constant)
open ResponseSamplerLocal (constant bind eval_bind eval_constant eval_map bounded_bind bounded_map bounded_constant)
open ResponseSamplerLink (Relation Live)
open MeasuredProgramPlan (Plan Bounded eval)
open EffectBound (pull pull_continueWith)
open scoped Classical
open ResponseSamplerLink (Final)
open UniformCollision (slotCoins fairBits)
open PendingSelection (decodePosition)
open RepairOperation (ipull_sample ipull_pure)
open InstrumentComposition (sample)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {α β Y : Type} {d D k w t s : ℕ}

/-- The relation used at a draw is stable under taking the same mixture on both sides. -/
def Mixtures (R : Relation d D) : Prop :=
  ∀ {Z : Type} [Fintype Z] (μ : PMF Z) (A : Z → Operator d) (B : Z → Operator D),
    (∀ z, R (A z) (B z)) → R (∑ z, (μ z).toReal • A z) (∑ z, (μ z).toReal • B z)

def Draw (R : Relation d D) (P : Plan α D k) (s : ℕ) (W : Program α d) : Prop :=
  ∀ (A : α → Operator d) (B : α → Operator D),
    (∀ z, R (A z) (B z)) → R (pull W A) (eval P s [] B)

def Fair (P : Plan (Bits w) D k) : Prop :=
  ∀ B, eval P 1 [] B = ∑ z, ((PMF.uniformOfFintype (Bits w)) z).toReal • B z

theorem pull_draw {Z : Type} [Fintype Z] (μ : PMF Z) (A : Z → Operator d) :
    pull (Program.draw μ d) A = ∑ z, (μ z).toReal • A z :=
  ipull_sample μ A

variable {R S : Relation d D} {P : Plan α D k} {W : Program α d}

theorem Fair.draw {T : Plan (Bits w) D k} (coins : Fair T) (mix : Mixtures R) :
    Draw R T 1 (fairBits d w) := by
  intro A B h
  rw [fairBits,pull_draw,coins B]
  exact mix _ A B h

theorem Fair.slot {T : Plan (Bits w) D k} (coins : Fair T) (mix : Mixtures R) :
    Draw R (ResponseSamplerLocal.map T (PermutationDecoder.binary w)) 1 (slotCoins d w) := by
  intro A B h
  rw [slotCoins,pull_continueWith,eval_map]
  simp only [pull_constant]
  exact coins.draw mix _ _ fun z => h _

theorem Draw.live (coins : Draw R P s W)
    {Q : α → Plan (Option β) D k} {V : α → Program (Option Y) d} {f : Y → β}
    (law : ∀ a, Live R S f (Q a) t (V a)) :
    Live R S f (bind P s Q) (s+t) (W.continueWith V) := by
  intro A B ha hb h
  rw [pull_continueWith,eval_bind]
  exact coins _ _ fun z => law z A B ha hb h

theorem Draw.final (coins : Draw R P s W)
    {Q : α → Plan (Option Y) D k} {V : α → Program (Option Y) d}
    (law : ∀ a, Final R (Q a) t (V a)) :
    Final R (bind P s Q) (s+t) (W.continueWith V) := by
  intro test h
  rw [pull_continueWith,eval_bind]
  exact coins _ _ fun z => law z test h

end

end OwfCommit.RecorderConstructionDraw
