import OwfCommit.Recording.ResponseSampler.Law

/-! Boolean complements give the same two-sided bound for the original uniform sampler. -/
namespace OwfCommit.ResponseSamplerDistance

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open scoped Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open ResponseSamplerLaw (input Samplable)

theorem complement {X : Type} (μ : PMF X) (test : X → Bool) :
    ((μ.map test) true).toReal + ((μ.map (Bool.not ∘ test)) true).toReal = 1 := by
  have flip (ν : PMF Bool) : (ν.map Bool.not) true = ν false := by
    rw [PMF.map_apply,tsum_fintype,Fintype.sum_bool]
    simp
  rw [← PMF.map_comp,flip]
  have h : (∑ b, ((μ.map test) b).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ _),
      show (∑ b, (μ.map test) b) = 1 from
        (tsum_fintype _).symm.trans (μ.map test).tsum_coe, ENNReal.toReal_one]
  rw [Fintype.sum_bool] at h
  exact h

theorem distance {X : Type} {μ ν : PMF X} {ε : ℝ}
    (bound : ∀ t : X → Bool, ((μ.map t) true).toReal ≤ ((ν.map t) true).toReal + ε)
    (t : X → Bool) :
    |((μ.map t) true).toReal - ((ν.map t) true).toReal| ≤ ε := by
  apply abs_le.mpr
  constructor
  · linarith only [complement μ t,complement ν t,bound (Bool.not ∘ t)]
  · linarith only [bound t]

/-- A single generated code controls the two-sided error for all fixed inputs and tests. -/
theorem absolute {F : Family} {I : Index F} {A : F.Attack} (H : Samplable I A) (k : ℕ) :
    ∃ P : Code backend (input I), ∀ᶠ n in atTop,
      ∀ (key : Bits (I.length n)) (x : Bits (F.input n)) (test : Option (Bits (F.input n)) → Bool),
        |(((F.baseResponse A n (I.index n key) x).map test) true).toReal -
          (((observe P n (F.input n) (append key x)).map test) true).toReal| ≤ inversePower n k := by
  obtain ⟨P,bound⟩ := H k
  refine ⟨P,?_⟩
  filter_upwards [bound] with n h key x test
  exact distance (h key x) test

end
end OwfCommit.ResponseSamplerDistance
