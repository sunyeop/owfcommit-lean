import OwfCommit.Circuits.Interactions.ReachTraceTrial
import OwfCommit.Circuits.GateLists.Alphabet

/-!
# The unrestricted network in an honest round

Coverage is only needed along honest executions. The two interfaces
share the same reply alphabet, so the entire sampled instruments agree,
including their outcome representation. Invalid cycles are handled by
the same identity channel.
-/
namespace OwfCommit.CircuitModel.NandVerifier.Covers

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open CircuitAlphabet (programs)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2600

variable {A : NandVerifier} {P : BitProtocol} {U : ℕ → ℕ} (H : A.Covers P U)
include H

theorem realRound_eq (J : Round) (C : Cycle J.h) :
    SampledHonest.realRound programs A.logic.denote P J.n J.h J.graph C J.d J.i =
    SampledHonest.realRound programs A.denote P J.n J.h J.graph C J.d J.i := by
  unfold SampledHonest.realRound
  split
  · rename_i valid
    exact H.sampled_eq J C valid.1 valid.2
  · rfl

theorem realRound (J : Round) (C : Cycle J.h) {r : ℕ} (ρ : JointOperator J.d r) :
    (SampledHonest.realRound programs A.logic.denote P J.n J.h J.graph C J.d J.i).branch () ρ =
    (SampledHonest.realRound programs A.denote P J.n J.h J.graph C J.d J.i).branch () ρ :=
  congrArg (fun I : Instrument Unit J.d => I.branch () ρ) (H.realRound_eq J C)

end
end OwfCommit.CircuitModel.NandVerifier.Covers
