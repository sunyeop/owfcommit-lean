import OwfCommit.Circuits.Uniform.NetworkViews
import OwfCommit.Circuits.GateLists.NandViews
import OwfCommit.Circuits.Interactions.ReachTrace
import OwfCommit.Circuits.Interactions.ReachBound

/-!
# Exact realization on all honest interactive inputs

The circuit adversary has no packet-size restriction. The auxiliary
filter in the machine construction is invisible on every sampled
round, for every private and reference dimension. A single machine
works simultaneously over all security parameters and all statements.
-/
namespace OwfCommit.CircuitModel

open ArgumentReduction ClassicalInteraction HamiltonianProtocol GuessCircuitCost
open InputSizedVerifier (native)
open SharedOpeningProgram (Hardware)
open LengthNormalization (Secure)
open ProtocolConstructionEndpoint (protocol)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2700

theorem NandVerifier.Covers.equivalent {A : NandVerifier} {P : BitProtocol} {U : ℕ → ℕ}
    (hA : A.Covers P U) : Network.Equivalent P A.logic A.toHardware := by
  intro n h g C d i r ρ
  let J : Round := ⟨n,h,g,d,i⟩
  have e : SampledHonest.realRound CircuitAlphabet.programs (machine A.toHardware)
      P n h g C d i = SampledHonest.realRound native A.toHardware P n h g C d i := by
    have step : CircuitAlphabet.programs.round (machine A.toHardware) P n h g d i =
        native.round A.toHardware P n h g d i := machine_verifier A.toHardware P J
    unfold SampledHonest.realRound
    rw [step]
  rw [← e]
  exact (hA.realRound J C ρ).trans (A.correct.realRound P J C ρ)

namespace Network

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

theorem compile : ∃ select : Network → Hardware, ∀ A, Equivalent (protocol hf) A (select A) := by
  have h : ∀ B : Network, ∃ M : Hardware, Equivalent (protocol hf) B M := by
    intro B
    obtain ⟨c,k,U,_,H⟩ := NandVerifier.cover hf B
    exact ⟨_,H.equivalent⟩
  exact Classical.axiomOfChoice h

/-- Any test of entire interactive channels which is invariant under
joint channel equality has exactly the same possible results. -/
theorem forall_iff {Q : Network → Prop} {T : Hardware → Prop}
    (congr : ∀ A M, Equivalent (protocol hf) A M → (Q A ↔ T M)) :
    (∀ A, Q A) ↔ (∀ M, T M) := by
  constructor
  · exact fun a M => (congr _ M (realize _ M)).mp (a _)
  · obtain ⟨select,ok⟩ := compile hf
    exact fun m A => (congr A _ (ok A)).mpr (m (select A))

end Network
end
end OwfCommit.CircuitModel
