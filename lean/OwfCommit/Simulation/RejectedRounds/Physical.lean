import OwfCommit.Simulation.RejectedRounds.Law
import OwfCommit.Model.VerifierScopeWitness

/-! The one-Hadamard fallback is exact on the joint input of the actual verifier program in every unsupported round. -/
namespace OwfCommit.RejectedRoundPhysical

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open Matrix MatrixGuess VerifiedSimulation AdaptivePath AdaptiveVerifierProgram
open AdaptiveFairDraw (Follows follows_leaf follows_bind bit_law bits_law vector_law permutation_law)
open AdaptiveVerifierTree (taped session protocol Context marked closeRound trial trialAtPermutation
  branchTree matchedTree replyCall challengeCall terminalCall)
open InputSizedVerifier (reclock)
open scoped BigOperators Classical ENNReal
open RejectedRoundSession (Supported refused)
open VerifierScopeWitness (physical preserves physical_match)
open KrausEquality RewindCircuit
open scoped Kronecker
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.KrausEquality.action_tensor from OwfCommit.Quantum.KrausEquality

variable (A : Program) (P : BitProtocol) (J : Round) (bad : ¬ Supported A J)

local notation "nativeOp" => InputSizedVerifier.native.matchedInstrument A P J.n J.h J.graph J.d J.i
local notation "fallback" => (physical J.d).circuit (preserves J.d)

include bad in
theorem native_branch {r : ℕ} (ρ : JointOperator J.d r) :
    (nativeOp).branch true ρ = (1/2 : ℝ) • ρ := by
  rw [← InputSizedVerifier.matchedTree_branch A P J true ρ]
  exact RejectedRoundLaw.half (refused bad) P ρ

include bad in
theorem private_action (ρ : Operator J.d) :
    privateAction ((nativeOp).kraus true) ρ = (1/2 : ℝ) • ρ := by
  have h := OwfCommit.KrausEquality.action_tensor ((nativeOp).kraus true) ρ (1 : Operator 1)
  change (nativeOp).branch true (ρ ⊗ₖ (1 : Operator 1)) =
    privateAction ((nativeOp).kraus true) ρ ⊗ₖ (1 : Operator 1) at h
  rw [native_branch A P J bad] at h
  ext a b : 1
  have atIndex := congrArg (fun M : JointOperator J.d 1 => M (a,0) (b,0)) h.symm
  simpa [Matrix.kronecker_apply] using atIndex

include bad in
theorem agreement (ρ : Operator J.d) :
    privateAction ((nativeOp).kraus true) ρ = privateAction (matchedKraus fallback) ρ := by
  rw [private_action A P J bad,physical_match]

include bad in
theorem reference {r : ℕ} (ρ : JointOperator J.d r) :
    (fallback).matchedOutput (jointToOperator ρ) = jointToOperator ((nativeOp).branch true ρ) :=
  matchedOutput_eq_branch_of_matrixUnits _ _ (fun _ _ => (agreement A P J bad _).symm) ρ

end

end OwfCommit.RejectedRoundPhysical
