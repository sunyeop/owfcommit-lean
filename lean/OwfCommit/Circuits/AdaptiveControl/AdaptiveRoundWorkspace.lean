import OwfCommit.Circuits.AdaptiveControl.AdaptivePathDilation
import OwfCommit.Circuits.AdaptiveControl.AdaptiveStreamAddress
import OwfCommit.Model.BindingModelAdequacy
import OwfCommit.Commitment.PublicHiding

/-! The ideal round for the adaptive verifier uses one flag and a bounded
fine path record. These statements concern initialized operations and
workspace, including the workspace of the rewind using the same unitary. -/
namespace OwfCommit.AdaptiveRoundWorkspace
open ClassicalInteraction GuessCircuitCost VerifiedSimulation ArgumentReduction
open AdaptiveVerifierProgram AdaptiveVerifierTree AdaptiveMatchedWidth
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] AdaptiveVerifierTree.matchedTree AdaptivePathDilation.circuit

def layout (A : Program) (P : BitProtocol) (J : Round) : AdaptivePathDilation.Layout (matchedTree A P J) :=
  ⟨budget A P J.n J.h J.d,AdaptiveStreamAddress.matchedAddress A P J⟩

def idealRound (A : Program) (P : BitProtocol) (J : Round) : RewindCircuit.Circuit J.d :=
  AdaptivePathDilation.circuit (matchedTree A P J) (layout A P J) (native.matchedInstrument A P J.n J.h J.graph J.d J.i)
    (fun b ρ => (matchedTree_branch A P J b ρ).symm)

theorem matched (A : Program) (P : BitProtocol) (J : Round) {r : ℕ} (ρ : JointOperator J.d r) :
    (idealRound A P J).matchedOutput (jointToOperator ρ) =
      jointToOperator ((native.matchedInstrument A P J.n J.h J.graph J.d J.i).branch true ρ) :=
  AdaptivePathDilation.matchedOutput_eq _ _ _ _ ρ

theorem bits_le (A : Program) (P : BitProtocol) (J : Round) :
    Nat.clog 2 (idealRound A P J).workspace ≤ budget A P J.n J.h J.d + 1 := by
  rw [idealRound,AdaptivePathDilation.circuit_workspace]
  change Nat.clog 2 (2^(budget A P J.n J.h J.d+1)) ≤ _
  exact Nat.clog_le_of_le_pow le_rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : PublicHashKey.Index F) (f : FunctionFamily d)
local notation "P" => PublicTheorem.protocol I.wire f
local notation "N" => compactPrograms I f
local notation "codec" => TrafficCalendar.codec I.wire f
local notation "incoming" => TrafficArgument.incoming I f

def dilation : ((N).toWire codec incoming).FaithfulDilation where
  round A Q n h graph d i := idealRound A Q ⟨n,h,graph,d,i⟩
  matched A Q n h graph d i r ρ := by
    rw [compact_matched I f A Q ⟨n,h,graph,d,i⟩]
    exact matched A Q ⟨n,h,graph,d,i⟩ (r := r) ρ

open private OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial from OwfCommit.Arguments.HonestArgumentCost

/-- Bound the auxiliary qubits per round in the statistical simulation of the repeated graph
protocol. Uniform polynomial time also requires a bound on the time to generate the
gates. -/
theorem simulation {K R} (D : WitnessPreservingReduction K R)
    (hash : HonestArgumentCost.Polynomial F.input)
    (image : HonestArgumentCost.Polynomial d) :
    SourceSimulator.SecureWith (R := R) (CompiledViews.model D ((N).withSimulator codec incoming (dilation I f)).schedule.model)
        P ((N).withSimulator codec incoming (dilation I f)).compile ∧
      ∀ A : Program, ∃ c k : ℕ, ∀ J : Round,
        Nat.clog 2 (((dilation I f).round A P J.n J.h J.graph J.d J.i).workspace) ≤ c*(J.size+1)^k := by
  have hide := PublicHiding.statisticallyHiding BindingModelAdequacy.allTests I.wire f
  refine ⟨CompactVerifier.secureWith codec incoming N (B := BindingModelAdequacy.allTests) hide D (dilation I f),?_⟩
  intro A
  obtain ⟨rounds,coins⟩ := OwfCommit.HonestArgumentCost.protocol_rounds_and_coins_polynomial I.wire f hash image
  obtain ⟨c,k,allJ⟩ := budget_round_polynomial A P rounds coins
  exact ⟨c,k,fun J => (bits_le A P J).trans (allJ J)⟩

end
end OwfCommit.AdaptiveRoundWorkspace
