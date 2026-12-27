import OwfCommit.Circuits.Printing.CopyJoint
import OwfCommit.Circuits.Printing.VerifierIff

/-!
# Exact simulations for interactive circuits and finite programs

A translation must preserve the joint operator after any allowed continuation
of a reported outcome. This also preserves correlations with a reference
system. The first request to a statement source retains its own encoding. A
verifier uses the same compiled program on valid requests and on requests
rejected by the public guard.
-/
namespace OwfCommit.PrintedCircuit.Static

open CircuitFreshSource (Source)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Fits)
open WordAlgorithmJoin (digits)
open SharedOpeningProgram (Hardware)
open AdaptiveVerifier (input)
open Dialogue (Stack Adaptive Fixed)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

/--
Two-way simulation for framed ports, parsed requests and verifier queries.
For each statement source, the circuit copy also preserves every outcome
mass, its probability-weighted posterior density, the support and the
joint distribution of the generated statement and state.
-/
structure Bridge : Prop where
  framed : ∀ {X : Type} {r q : X → ℕ} {u : X → Message},
    Fits r u → Polynomial r (frame r u) (digits q) → ∀ T : Dialogue.Law q,
      (Stack r (frame r u) T ↔ Fixed r (frame r u) T) ∧
      (Adaptive r (frame r u) T ↔ Fixed r (frame r u) T)
  parsed : ∀ {X : Type} {r q : X → ℕ} {u : X → Message},
    Parsed r u → Polynomial r u (digits q) → ∀ T : Dialogue.Law q,
      Stack r u T ↔ Fixed r (frame r u) T
  query : ∀ c k (T : Dialogue.Law (AdaptiveVerifier.width (c := c) (k := k))),
    Stack AdaptiveVerifier.size input T ↔
      Fixed AdaptiveVerifier.size (frame AdaptiveVerifier.size input) T
  verifier : ∀ M : Hardware, ∀ c k,
    ∃ V : Verifier, V.coefficient = c ∧ V.degree = k ∧ V.form = .framed ∧ V.Implements M
  install : ∀ V : Verifier, V.Implements V.adaptive.hardware
  initial : ∀ B : Source, ∀ T : Dialogue.Law B.data, Stack id CircuitAdaptiveSource.request T ↔ Fixed id CircuitAdaptiveSource.request T
  source : ∀ B : Source, ∃ C : Copy B, C.Matches ∧
    (∀ n i, C.origin.mass n (C.index n i) = B.law n i ∧
      C.origin.density n (C.index n i) = (B.law n i).toReal • (B.posterior n i).density) ∧
    (∀ n b, C.origin.mass n b ≠ 0 ↔ ∃ i ∈ (B.law n).support, C.index n i = b) ∧
    (∀ R, B.FalseOnly R ↔ C.origin.FalseOnly R) ∧
    (∀ n, C.origin.install.joint n = B.joint n) ∧
    (∀ R (a : B.FalseOnly R) (b : C.origin.FalseOnly R) n,
      (C.origin.generate n b).law = (B.generate a n).law)

/--
Construct the simulations before choosing a one-way family. In particular,
support on false statements is preserved in both directions for every
relation.
-/
theorem exact_interactive_simulation : Bridge := by
  refine ⟨fun h q T => ⟨Dialogue.stack_iff h q T,Dialogue.framed_iff h q T⟩,
    Dialogue.stack_iff_framed_circuit,Dialogue.verifier_query_iff,Verifier.framed_of_program,Verifier.to_program,
    Dialogue.source_request_iff,?_⟩
  intro B
  obtain ⟨C,h,a,b,f⟩ := Copy.faithful B
  exact ⟨C,h,a,b,f,h.joint,fun _ => h.law⟩

end
end OwfCommit.PrintedCircuit.Static
