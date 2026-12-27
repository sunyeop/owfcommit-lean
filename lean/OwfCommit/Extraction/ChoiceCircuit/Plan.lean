import OwfCommit.Extraction.ChoiceCircuit.Law
import OwfCommit.Binding.NativeTape

/-! A choice is made with four measured words. Rejecting an unordered pair or a padded site discards the independent unused tape. -/
namespace OwfCommit.ChoiceCircuitPlan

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

variable {T sites padded a b d p k : ℕ}

def choose (sites : ℕ) (i j : Fin T) (s : Fin padded) (tape : Fin T → Fin padded) :
    Option (Choice T sites padded) :=
  if h : i < j ∧ s.val < sites then some ⟨(i,j),h.1,s,h.2,tape⟩ else none

def plan (p k sites : ℕ) (stop : 2^a = T) (slot : 2^b = padded) :
    Plan (Option (Choice T sites padded)) (2^p) k :=
  ResponseSamplerLocal.bind (coins p k (route stop)) 1 fun i =>
    ResponseSamplerLocal.bind (coins p k (route stop)) 1 fun j =>
      ResponseSamplerLocal.bind (coins p k (route slot)) 1 fun s =>
        ResponseSamplerLocal.map (coins p k (tapeRoute T slot)) (choose sites i j s)

theorem sourceFit (stop : 2^a = T) (length : T*b ≤ k) : b ≤ k := by
  have h : 0 < T := by rw [← stop]; positivity
  exact (Nat.le_mul_of_pos_left _ h).trans length

theorem bounded (p sites : ℕ) (stop : 2^a = T) (slot : 2^b = padded)
    (position : a ≤ k) (length : T*b ≤ k) :
    Bounded (plan p k sites stop slot) 4 := by
  unfold plan
  exact bounded_bind (s := 3) _ _ _ (coins_bounded (route stop) position) fun _ =>
    bounded_bind (s := 2) _ _ _ (coins_bounded (route stop) position) fun _ =>
      bounded_bind (s := 1) _ _ _ (coins_bounded (route slot) (sourceFit stop length)) fun _ =>
        bounded_map _ _ _ (coins_bounded (tapeRoute T slot) length)

variable [Nonempty (Fin T)] [Nonempty (Fin padded)]

theorem law (T sites padded : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    sampleChoice T sites padded =
      (PMF.uniformOfFintype (Fin T)).bind fun i =>
        (PMF.uniformOfFintype (Fin T)).bind fun j =>
          (PMF.uniformOfFintype (Fin padded)).bind fun s =>
            (PMF.uniformOfFintype (Fin T → Fin padded)).map (choose sites i j s) := by
  rw [sampleChoice,NativeTape.Reader.uniform_pair,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext i
  rw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext j
  apply congrArg (PMF.bind _)
  funext s
  by_cases good : i < j ∧ s.val < sites
  · rw [dite_eq_left good]
    apply congrArg (fun f => (PMF.uniformOfFintype (Fin T → Fin padded)).map f)
    funext t
    rw [choose,dite_eq_left good]
  · rw [dite_eq_right good]
    have e : choose sites i j s = fun _ => none := by
      funext t
      rw [choose,dite_eq_right good]
    rw [e]
    exact (PMF.map_const _ _).symm

theorem draw [Fintype (Choice T sites padded)] {R : Relation d (2^p)}
    (M : Mixtures R) (stop : 2^a = T) (slot : 2^b = padded)
    (position : a ≤ k) (length : T*b ≤ k) :
    Draw R (plan p k sites stop slot) 4 (Program.draw (sampleChoice T sites padded) d) := by
  rw [law]
  unfold plan
  exact ChoiceCircuitLaw.bind (u := 3) (ChoiceCircuitLaw.random M (route stop) position) fun i =>
    ChoiceCircuitLaw.bind (u := 2) (ChoiceCircuitLaw.random M (route stop) position) fun j =>
      ChoiceCircuitLaw.bind (u := 1) (ChoiceCircuitLaw.random M (route slot) (sourceFit stop length)) fun s =>
        ChoiceCircuitLaw.map (choose sites i j s)
          (ChoiceCircuitLaw.random M (tapeRoute T slot) length)

end
end OwfCommit.ChoiceCircuitPlan
