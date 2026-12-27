import OwfCommit.Recording.ResponseSampler.Compute
import OwfCommit.Hashing.TargetReduction.Mean

/-! Averaging over selector bits preserves one uniform error bound for every Boolean test. -/
namespace OwfCommit.ResponseSamplerMix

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

open ResponseSamplerLaw ResponseSamplerTrial ResponseSamplerWidth
open UniformCollisionBackend (Attack index typedHash)
open TargetReductionMean (uniform_real avg_sub avg_upper)
open HonestImplementationWidth (polynomial)
open NormalizationInput (Uniform)

variable {F : Family} {I : Index F} {w : ℕ → ℕ}

abbrev Feed (I : Index F) (w : ℕ → ℕ) :=
  ∀ n, Bits (w n) → Bits (F.width n) → Bits (input I n)

def Runs (I : Index F) (a : Attack F) (f : Feed I w) : Prop :=
  ∀ k : ℕ, ∃ P : Code backend w, ∀ᶠ n in atTop,
    ∀ (u : Bits (w n)) (test : Option (Bits (pairWidth F n)) → Bool),
      (((joint (a n) (fun x => I.wire.read n (f n u x))).map test) true).toReal ≤
        (((observe P n (pairWidth F n) u).map test) true).toReal + inversePower n k

theorem average {X Y : Type} [Fintype X] [Nonempty X] {p q : X → PMF Y}
    (test : Y → Bool) {ε : ℝ}
    (h : ∀ x, (((p x).map test) true).toReal ≤ (((q x).map test) true).toReal + ε) :
    ((((PMF.uniformOfFintype X).bind p).map test) true).toReal ≤
      ((((PMF.uniformOfFintype X).bind q).map test) true).toReal + ε := by
  rw [PMF.map_bind,PMF.map_bind,uniform_real,uniform_real,← sub_le_iff_le_add',← avg_sub]
  exact avg_upper fun x => sub_le_iff_le_add'.mpr (h x)

variable {T : Type} {compile : T → Attack F} {A : T}

theorem combine (C : IndexedWireHash.Code I) (k : ℕ)
    (P : Code backend (supplied I))
    (ok : ∀ᶠ n in atTop, ∀ (u : Bits (supplied I n)) (test : Option (Bits (F.input n)) → Bool),
      (((trial I (compile A n) u).map test) true).toReal ≤
        (((observe P n (F.input n) u).map test) true).toReal + inversePower n k) :
    ∃ Q : Code backend (input I), ∀ᶠ n in atTop, ∀ (key : Bits (I.length n))
      (y : Bits (F.input n)) (test : Option (Bits (F.input n)) → Bool),
      ((((typedHash F compile).baseResponse A n (I.index n key) y).map test) true).toReal ≤
        (((observe Q n (F.input n) (append key y)).map test) true).toReal + inversePower n k := by
  refine ⟨.fair (polynomial (inputCode C)) (polynomial (choiceCode C)) (choiceCode C) P,?_⟩
  filter_upwards [ok] with n h key y test
  rw [response,observe]
  exact average test (fun t => h (append (append key y) t) test)

end
end OwfCommit.ResponseSamplerMix
