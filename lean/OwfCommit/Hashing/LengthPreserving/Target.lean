import OwfCommit.Hashing.LengthPreserving.Endpoint
import OwfCommit.Binding.Reduction.UniformCollisionRegistration

/-! Convert a base reduction with an equal-length output into the native target reduction. The external base theorem must still apply to the specified uniform classical target and response. -/
namespace OwfCommit.LengthPreservingHashTarget

open Filter NativeTargetHash
open UniformInverter (backend)
open FairTapeMachine (original Code)
open LengthPreservingHashField (square)
open LengthPreservingHashSize (Size input)
open LengthPreservingHashGame (success)
open PooledInverterSynthesis (Polynomial)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} (f : FunctionFamily d) (S : Size d) (F : Family)

/-- Only the classical uniform first message and the prescribed response to it
enter the hypothesis. The input and output of the hash theorem's one-way
primitive are both v(n) bits. -/
def Base : Prop :=
  ∀ (A : F.Attack) (k : ℕ),
    (∃ᶠ (n : ℕ) in atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤
      F.baseExperiment n (PMF.uniformOfFintype (Bits (F.input n))) (F.baseResponse A n) true) →
    ∃ (P : Code backend S.v) (j : ℕ), ∃ᶠ n in atTop,
      (↑(n + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ success (square f (input S) S.output) P n

def target (hd : Polynomial d) (B : Base f S F) :
    ClassicalTargetReduction F (original backend d) f :=
  UniformCollisionRegistration.ofBaseInversion F fun A k h => by
    obtain ⟨P,j,freq⟩ := B A k h
    obtain ⟨Q,le⟩ := LengthPreservingHashGame.reduction f (input S) S.output hd S.program P
    exact ⟨Q,j,freq.mono (fun n hn => hn.trans (le n))⟩

end

end OwfCommit.LengthPreservingHashTarget
