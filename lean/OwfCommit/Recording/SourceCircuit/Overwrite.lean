import OwfCommit.Recording.SourceCircuit.Reset
import OwfCommit.Recording.EstimatorCircuit.Decoder
import OwfCommit.Opening.OpeningNativeCanonical

/-! A measurement supplies the old basis bits for the deterministic overwrite.
The controller reads the new bits directly from its classical input. -/
namespace OwfCommit.SourceCircuit

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open ResponseSamplerData (Serves)
open TrialSubspace TrialSubspace.Emit
open FiniteGateSet (basis)
open WordAlgorithmBit
open private OwfCommit.OpeningNativeCanonical.basis_zero from OwfCommit.Opening.OpeningNativeCanonical
noncomputable section
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem symm_zero (p : ℕ) : (basis p).symm 0 = fun _ => false := by
  rw [← OwfCommit.OpeningNativeCanonical.basis_zero p,Equiv.symm_apply_apply]

theorem zero_bits {X : Type} {r p : X → ℕ} {u : X → Word}
    (input : Fits r u) (P : Computes r u (digits p)) :
    Computes r u (fun x => List.ofFn ((basis (p x)).symm 0)) := by
  apply (uniformBits input P false).output
  intro x
  rw [symm_zero,List.ofFn_const]

variable {X : Type} {r p k : X → ℕ} {u : X → Word}

theorem overwrite_serves {z : ∀ x, Fin (2^p x)} (fit : ∀ x, p x ≤ k x)
    (input : Fits r u) (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (Z : Computes r u (fun x => List.ofFn ((basis (p x)).symm (z x)))) :
    Serves r u (fun x => (overwrite (z x) (fit x)).plan) (fun _ => 2) (fun _ _ => []) := by
  apply seq_serves (m := fun _ => 1) (fun x j => writeRun j (z x) (fit x))
    (measure_serves fit input P K) K (number input 1)
  intro Y s v a j H A
  exact write_serves (a := j) (b := fun i => z (a i)) (fun i => fit (a i))
    H.fit (H.get P) (H.get K) A (H.get Z)

end
end OwfCommit.SourceCircuit
