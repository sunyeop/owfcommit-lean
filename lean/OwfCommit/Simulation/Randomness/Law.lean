import OwfCommit.Simulation.Randomness.Bits
import OwfCommit.Simulation.Randomness.Fresh
import OwfCommit.Arguments.Verifiers.InputSizedVerifier

/-! The adaptive simulator round as a uniform sum of verifier interactions.
The law holds for both outcomes and for an arbitrary reference register.
Only one fixed-width array of sender bits is needed. -/
namespace OwfCommit.SimulatorCoinsLaw

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram
open AdaptiveVerifierTree (protocol closeRound trialAtPermutation branchTree tree_smul)
open SimulatorCoinsMean SimulatorCoinsFresh SimulatorCoinsBits SimulatorCoinsTrial
open scoped BigOperators Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable (A : Program) (P : BitProtocol) (J : Round) {r : ℕ}

private def supplied (g : Option (Relabeling J.h)) (C : Cycle J.h) (G : Graph J.h)
    (t : TapeVector P J.n J.h) : Tree Bool J.d :=
  protocol A P J (fun i => G ((edgeOrder J.h).get i))
    (fun i => some (t ((edgeOrder J.h).get i))) (List.finRange (entries J.h))
    (History.start J.h,false) (closeRound A P J g C (fun e => t e.val))

/-- The first vector contributes all disclosed coordinates, the second
all other coordinates. Only the former ever occur in the final opening. -/
private theorem trial_avg (g : Option (Relabeling J.h)) (C : Cycle J.h) (G : Graph J.h)
    (z : Bool) (ρ : JointOperator J.d r) :
    avg (fun t : TapeVector P J.n J.h =>
      (AdaptiveVerifierTree.trial A P J g C (fun e => t e.val) G).apply z ρ) =
    avg (fun t : TapeVector P J.n J.h => (supplied A P J g C G t).apply z ρ) := by
  rw [← avg_stitch C (fun t : TapeVector P J.n J.h => (supplied A P J g C G t).apply z ρ)]
  apply avg_congr
  intro t
  let E := (wire A P J).pre.engine g.isNone
  let saved := (E.plan C (fun e => t e.val)).retained
  change (protocol A P J (fun i => G ((edgeOrder J.h).get i)) saved (List.finRange (entries J.h))
    (History.start J.h,false) (closeRound A P J g C (fun e => t e.val))).apply z ρ = _
  rw [protocol_avg A P J _ _ _ _ _ z ρ (List.nodup_finRange _)]
  apply avg_congr
  intro s
  have same : fill P J saved s = fun i => some (stitch C t s ((edgeOrder J.h).get i)) := by
    funext i
    let e := (edgeOrder J.h).get i
    change some ((if _he : e ∈ C then some (t e) else none).getD (s e)) = some (stitch C t s e)
    by_cases mem : e ∈ C <;> simp [stitch,mem]
  have disclosed : (fun e : ↥C => stitch C t s e.val) = (fun e : ↥C => t e.val) := by
    funext e
    exact ite_eq_left e.property
  rw [same,supplied,disclosed]

theorem trialAtPermutation_avg (b : Bool) (π : Relabeling J.h)
    (z : Bool) (ρ : JointOperator J.d r) :
    (trialAtPermutation A P J b π).apply z ρ =
      avg (fun t : TapeVector P J.n J.h => (fixed A P J b π t).apply z ρ) := by
  rw [trialAtPermutation,avg_bind (AdaptiveFairDraw.vector_law P J.n J.h J.d)]
  cases b with
  | false => exact trial_avg A P J (some π) Finset.univ (relabelGraph π J.graph) z ρ
  | true => exact trial_avg A P J none (orderedCycle π) (fun e => decide (e ∈ orderedCycle π)) z ρ

theorem branchTree_avg (b : Bool) (z : Bool) (ρ : JointOperator J.d r) :
    (branchTree A P J b).apply z ρ =
      avg (fun x : Bits (ranks J.n J.h) => avg (fun t : TapeVector P J.n J.h =>
        (fixed A P J b (decode J.n J.h x) t).apply z ρ)) := by
  have mass (π : Relabeling J.h) :
      (AdaptiveFairDraw.permutation J.h J.d J.n).apply π ρ =
      ((PermutationDecoder.fromBits J.h J.n) π).toReal • ρ :=
    AdaptiveFairDraw.permutation_law J.h J.d J.n π ρ
  rw [branchTree,Tree.bind_apply]
  simp only [mass,tree_smul,trialAtPermutation_avg]
  rw [← decode_law,avg_map]

/-- After fixing the fair register, the original verifier machine still
uses the full public round size for both clocks. -/
def trial (x : Bits (width P J.n J.h)) : Tree Bool J.d :=
  fixed (InputSizedVerifier.reclock A J.size) P J (guess x)
    (perm P J.n J.h x) (tapes P J.n J.h x)

theorem matchedTree_avg (z : Bool) (ρ : JointOperator J.d r) :
    (InputSizedVerifier.matchedTree A P J).apply z ρ =
      avg (fun x => (trial A P J x).apply z ρ) := by
  let B := InputSizedVerifier.reclock A J.size
  let f := fun p : Bool × Bits (ranks J.n J.h) × TapeVector P J.n J.h =>
    (fixed B P J p.1 (decode J.n J.h p.2.1) p.2.2).apply z ρ
  change (AdaptiveVerifierTree.matchedTree B P J).apply z ρ =
    avg (fun x => f (layout P J.n J.h x))
  rw [avg_equiv,avg_prod,AdaptiveVerifierTree.matchedTree,
    avg_bind (AdaptiveFairDraw.bit_law J.d)]
  apply avg_congr
  intro b
  rw [branchTree_avg,avg_prod (fun p => f (b,p))]

theorem matchedTree_apply (z : Bool) (ρ : JointOperator J.d r) :
    (InputSizedVerifier.matchedTree A P J).apply z ρ =
      ((2 : ℝ) ^ width P J.n J.h)⁻¹ • ∑ x, (trial A P J x).apply z ρ := by
  rw [matchedTree_avg,avg]
  simp

theorem native_apply (z : Bool) (ρ : JointOperator J.d r) :
    (InputSizedVerifier.native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch z ρ =
      ((2 : ℝ) ^ width P J.n J.h)⁻¹ • ∑ x, (trial A P J x).apply z ρ := by
  rw [← InputSizedVerifier.matchedTree_branch A P J,matchedTree_apply]

end
end OwfCommit.SimulatorCoinsLaw
