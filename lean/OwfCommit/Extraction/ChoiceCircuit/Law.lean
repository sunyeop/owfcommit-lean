import OwfCommit.Recording.Construction.Draw
import OwfCommit.Extraction.HonestSuffix.Coins
import OwfCommit.Extraction.NativeIHSource

/-! Measured draws compose under arbitrary finite postprocessing and successive independent or conditional draws. -/
namespace OwfCommit.ChoiceCircuitLaw

open ClassicalInteraction
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan Bounded eval)
open RecorderConstructionDraw (Mixtures Draw pull_draw)
open ResponseSamplerLocal (eval_bind eval_map bounded_bind bounded_map)
open ResponseSamplerLink (Relation)
open EffectBound (pull)
open RepairOperation (route tapeRoute coins coins_draw coins_bounded ipull_sample ipull_pure)
open NativeIHSource (Choice sampleChoice)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {d D t u k p c : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {R : Relation d D} {P : Plan X D k} {μ : PMF X}

theorem composed (a : PMF X) (b : X → PMF Y) (A : Y → Operator d) :
    pull (Program.draw (a.bind b) d) A =
      pull (Program.draw a d) (fun x => pull (Program.draw (b x) d) A) := by
  simp only [pull_draw,PMF.bind_apply,tsum_fintype]
  have law (y) : (∑ x, a x * b x y).toReal =
      ∑ x, (a x).toReal * (b x y).toReal := by
    rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (a.apply_ne_top x) ((b x).apply_ne_top y))]
    simp only [ENNReal.toReal_mul]
  simp only [law,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem bind {Q : X → Plan Y D k} {b : X → PMF Y}
    (H : Draw R P t (Program.draw μ d))
    (G : ∀ x, Draw R (Q x) u (Program.draw (b x) d)) :
    Draw R (ResponseSamplerLocal.bind P t Q) (t+u) (Program.draw (μ.bind b) d) := by
  intro A B h
  rw [composed,eval_bind]
  exact H _ _ (fun x => G x A B h)

theorem map (f : X → Y) (H : Draw R P t (Program.draw μ d)) :
    Draw R (ResponseSamplerLocal.map P f) t (Program.draw (μ.map f) d) := by
  intro A B h
  rw [PMF.map,composed,eval_map]
  apply H
  intro x
  have e : pull (Program.draw (PMF.pure (f x)) d) A = A (f x) := ipull_pure _ _
  simp only [Function.comp_apply,e]
  exact h _

theorem random [Nonempty X] {R : Relation d (2^p)} (M : Mixtures R)
    (f : Bits c ≃ X) (size : c ≤ k) :
    Draw R (coins p k f) 1 (Program.draw (PMF.uniformOfFintype X) d) := by
  intro A B h
  have e := coins_draw (p := p) (Function.Embedding.refl (Fin (2^p))) f size B
  rw [ipull_sample] at e
  have eq : eval (coins p k f) 1 [] B =
      ∑ z, ((PMF.uniformOfFintype X) z).toReal • B z := e
  rw [pull_draw,eq]
  exact M _ A B h

end
end OwfCommit.ChoiceCircuitLaw
