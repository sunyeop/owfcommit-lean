import OwfCommit.Simulation.RejectedRounds.Session

/-! When the block interpreter refuses every query, the actual matched tree is the fair identity channel on the entire joint state. -/
namespace OwfCommit.RejectedRoundLaw

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol InstrumentComposition
open Matrix MatrixGuess VerifiedSimulation AdaptivePath AdaptiveVerifierProgram
open AdaptiveFairDraw (Follows follows_leaf follows_bind bit_law bits_law vector_law permutation_law)
open AdaptiveVerifierTree (taped session protocol Context marked closeRound trial trialAtPermutation
  branchTree matchedTree replyCall challengeCall terminalCall)
open InputSizedVerifier (reclock)
open scoped BigOperators Classical ENNReal
open RejectedRoundSession (Silent edges erase)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {A : Program} {J : Round} (silent : Silent A J) (P : BitProtocol)

include silent in
theorem closing (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (hist : Context J) :
    closeRound A P J guess C tapes hist = .leaf guess.isSome := by
  unfold Silent at silent
  cases guess <;> simp [closeRound,marked,challengeCall,terminalCall,silent,Tree.bind]

include silent in
theorem runTrial (guess : Option (Relabeling J.h)) (C : Cycle J.h)
    (tapes : CycleTapes P J.n C) (G : Graph J.h) :
    Follows (trial A P J guess C tapes G) (PMF.pure guess.isSome) := by
  unfold trial
  apply edges silent
  intro h
  rw [closing silent]
  exact follows_leaf _ _

include silent in
theorem fixed (b : Bool) (π : Relabeling J.h) :
    Follows (trialAtPermutation A P J b π) (PMF.pure (!b)) := by
  rw [trialAtPermutation]
  apply erase (vector_law P J.n J.h J.d)
  intro s r z ρ
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    exact runTrial silent P _ _ _ _ z ρ

include silent in
theorem branch (b : Bool) : Follows (branchTree A P J b) (PMF.pure (!b)) :=
  erase (permutation_law J.h J.d J.n) (fixed silent P b)

include silent in
theorem fair : Follows (matchedTree A P J) (PMF.uniformOfFintype Bool) := by
  have eq : (PMF.uniformOfFintype Bool).bind (fun b => PMF.pure (!b)) =
      PMF.uniformOfFintype Bool := by
    let e : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
    exact PermutationDecoder.map_uniform e
  rw [← eq,matchedTree]
  intro r z ρ
  exact follows_bind (bit_law _) (branch silent P) z ρ

include silent in
theorem half {r : ℕ} (ρ : JointOperator J.d r) :
    (matchedTree A P J).apply true ρ = (1/2 : ℝ) • ρ := by
  rw [fair silent P true ρ]
  simp [PMF.uniformOfFintype_apply,one_div]

end

end OwfCommit.RejectedRoundLaw
