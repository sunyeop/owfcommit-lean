import V19PickProofLaw
import NativeTape

/-! A choice is made with four measured words. Rejecting an unordered pair or a padded site discards the independent unused tape. -/
namespace OwfCommit.V19PickProofPlan

open ClassicalInteraction
open V19HeavyParentInstrument (Program)
open V19FlowProofPlan (Plan Bounded eval)
open V19CampaignProofDraw (Mixtures Draw pull_draw)
open V19ResponderProofLocal (eval_bind eval_map bounded_bind bounded_map)
open V19ResponderProofLink (Relation)
open V19PropagateProof (pull)
open V19MotionProof (route tapeRoute coins coins_draw coins_bounded ipull_sample ipull_pure)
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
  V19ResponderProofLocal.bind (coins p k (route stop)) 1 fun i =>
    V19ResponderProofLocal.bind (coins p k (route stop)) 1 fun j =>
      V19ResponderProofLocal.bind (coins p k (route slot)) 1 fun s =>
        V19ResponderProofLocal.map (coins p k (tapeRoute T slot)) (choose sites i j s)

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
  exact V19PickProofLaw.bind (u := 3) (V19PickProofLaw.random M (route stop) position) fun i =>
    V19PickProofLaw.bind (u := 2) (V19PickProofLaw.random M (route stop) position) fun j =>
      V19PickProofLaw.bind (u := 1) (V19PickProofLaw.random M (route slot) (sourceFit stop length)) fun s =>
        V19PickProofLaw.map (choose sites i j s)
          (V19PickProofLaw.random M (tapeRoute T slot) length)

end
end OwfCommit.V19PickProofPlan
