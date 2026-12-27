import OwfCommit.Hashing.PublicHashKey
import OwfCommit.Hashing.LengthPreserving.Read

/-! Uniform approximation of the base response for every fixed classical
key and target. The same program works for all tests at all large lengths. -/
namespace OwfCommit.ResponseSamplerLaw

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

abbrev input {F : Family} (I : Index F) (n : ℕ) := I.length n + F.input n

def Samplable {F : Family} (I : Index F) (A : F.Attack) : Prop :=
  ∀ k : ℕ, ∃ P : Code backend (input I), ∀ᶠ n in atTop,
    ∀ (key : Bits (I.length n)) (x : Bits (F.input n)) (test : Option (Bits (F.input n)) → Bool),
      (((F.baseResponse A n (I.index n key) x).map test) true).toReal ≤
        (((observe P n (F.input n) (append key x)).map test) true).toReal + inversePower n k

end
end OwfCommit.ResponseSamplerLaw
