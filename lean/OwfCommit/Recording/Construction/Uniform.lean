import OwfCommit.Recording.Construction.Pipeline
import OwfCommit.Recording.ResponseSampler.Compose

/-! Run the initialization and draw the public label seed internally before the tagged procedure. -/
namespace OwfCommit.RecorderConstructionUniform

open ClassicalInteraction Matrix
open MeasuredProgramPlan (Plan Bounded)
open MeasuredProgramSpec (record)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (thenDo)
open RecorderConstructionPipeline (Body seeded)
open RecorderConstructionStart (program)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p k n s t w : X → ℕ} {u : X → Word}
  {Q : ∀ x, Body (n x) (w x) (p x) (k x)}

def Generates (r : X → ℕ) (u : X → Word)
    (Q : ∀ x, Body (n x) (w x) (p x) (k x)) (t : X → ℕ) : Prop :=
  ∀ {Y : Type} {a : Y → ℕ} {v : Y → Word} (f : Y → X)
    (z : ∀ y, Bits (w (f y))), Access r u a v f →
    Computes a v (fun y => List.ofFn (z y)) →
    Serves a v (fun y => Q (f y) (z y)) (fun y => t (f y)) (fun _ => record)

theorem coins (fit : Fits r u) (P : Computes r u (digits p))
    (K : Computes r u (digits k)) (W : Computes r u (digits w))
    (gen : Generates r u Q t) :
    Serves r u (fun x => seeded (Q x)) (fun x => 1 + t x) (fun _ => record) := by
  apply thenDo Q (HonestSuffixCoins.serves fit P K W) K (number fit 1)
  intro Y a v f h H _ _ Z
  exact gen f _ H Z

theorem complete {init : ∀ x, Plan Unit (2^p x) (k x)} {a : X → Unit → Word}
    (fit : Fits r u) (P : Computes r u (digits p))
    (K : Computes r u (digits k)) (W : Computes r u (digits w)) (S : Computes r u (digits s))
    (setup : Serves r u init s a) (gen : Generates r u Q t) :
    Serves r u (fun x => program (init x) (s x) (seeded (Q x)))
      (fun x => s x + (1 + t x)) (fun _ => record) := by
  apply thenDo (m := fun x => 1 + t x) (fun x _ => seeded (Q x)) setup K S
  intro Y a v f h H _ _ _
  exact (coins fit P K W gen).pull H

end

end OwfCommit.RecorderConstructionUniform
