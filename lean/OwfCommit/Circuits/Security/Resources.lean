import OwfCommit.Circuits.Interactions.InteractionCost
import OwfCommit.Circuits.Participants.VerifierCost
import OwfCommit.Transcripts.Encoding.Basic

/-!
# Worst-case costs for the same commitment and reduction

The budgets quantify over the support of each classical trace or
over the indices of the actual verifier channel. A selector is fixed
before all input sizes, stopping rules, tapes and private states.
-/
namespace OwfCommit.CircuitResources

open ArgumentReduction
open CircuitInteractionCost
open CircuitModel (Network NandProver)
open CircuitSelector (Tables Source)
open WordAlgorithmGrowth (Poly)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open UniformDirectedCompiler (Compiler)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2900

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

def Senders (P : BitProtocol) : Prop :=
  ∀ B : Network, ∃ (T : Tables) (H : T.Implements (Source.network B)) (budget : ℕ → ℕ),
    H.replace B.denote = B.denote ∧ Poly id budget ∧
    ∀ n live z, z ∈ (Bit.trace B P n live).law.support →
      z.2.length ≤ P.rounds n + 4 ∧ work B T n z.2 ≤ budget n

theorem senders : Senders (protocol hf) :=
  fun B => Bit.constructed B hf

structure Argument {R : Relation} (C : Compiler R) (P : BitProtocol) : Prop where
  verifier : CircuitVerifierCost.Certified C.toBinary.toReduction P
  prover : ∀ A : NandProver R, ∃ (T : Tables) (H : T.Implements (Source.network A.network)),
    H.replace A.network.denote = A.network.denote ∧
    Graph.Efficient A C.toBinary.toReduction P T

theorem argument {R : Relation} (C : Compiler R) : Argument C (protocol hf) :=
  ⟨CircuitVerifierCost.certified hf C,fun A => Graph.constructed A C.toBinary.toReduction hf⟩

end
end OwfCommit.CircuitResources
