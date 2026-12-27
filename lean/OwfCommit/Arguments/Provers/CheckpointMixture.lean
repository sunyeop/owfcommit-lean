import OwfCommit.Arguments.Provers.MixedOpening
import OwfCommit.Arguments.Provers.PathMean

/-! Use the finite support of the native prefix distribution to initialize
one sender, even when the set of possible classical histories is infinite. -/
namespace OwfCommit.NPCheckpointMixture
open NativeSenderOpening NPOpeningAttack
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X : Type} (μ : PMF X) (finite : μ.support.Finite) (branch : X → Circuit)
  (S : OpeningTest) (finish : ∀ x, Transcript → (branch x).Control → Preparation (branch x).memory S.dim)
  (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

private noncomputable def enumeration :=
  @Fintype.equivFin μ.support finite.fintype |>.symm

open private OwfCommit.NPMixedOpening.labelLaw from OwfCommit.Arguments.Provers.MixedOpening

local notation "idx" => enumeration μ finite
local notation "weights" => OwfCommit.NPMixedOpening.labelLaw μ idx
local notation "sender" => fun i => branch ((idx) i).val
local notation "terminal" => fun i => finish ((idx) i).val

def circuit : Circuit := NPMixedCommit.commitCircuit sender weights

def opening := NPMixedOpening.mixedFinish sender weights S terminal

/-- The private choice is made before the external receiver runs.
The same public transcript is used for the final projection in each branch. -/
theorem guarded (positive : 0 < P.rounds n) :
    preparedDensity (circuit μ finite branch) S
      (restrictToTranscript (circuit μ finite branch) S (opening μ finite branch S finish)) P n live =
    NPPathMean.mean μ (fun x => preparedDensity (branch x) S
      (restrictToTranscript (branch x) S (finish x)) P n live) := by
  refine (NPMixedOpening.guardedPreparedDensity_eq sender weights S terminal P n live positive).trans ?_
  rw [NPPathMean.enumerated μ idx]
  rfl

end
end OwfCommit.NPCheckpointMixture
