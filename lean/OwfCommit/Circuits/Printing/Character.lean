import OwfCommit.Circuits.Printing.Stack
import OwfCommit.Circuits.Printing.Reframe

/-!
# Exact simulation for requests with a recoverable public clock

A binary field can encode a public clock much larger than the length of the
request. The circuit receives a unary frame so that its input length can pay
for the computation. The finite program and its observer read the original
request.
-/
namespace OwfCommit.PrintedCircuit.Static.Dialogue

open CircuitFeedforward (poly_iff)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Fits)
open WordAlgorithmJoin (digits)
open AdaptiveVerifier (input Input)
open CircuitAdaptiveSource (request)
open CircuitFreshSource (Source)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000

variable {X : Type} {r q : X → ℕ} {u : X → Message}

/--
If the clock and request boundary are recoverable and the private width is
computable, framing the circuit input preserves exactly the operations
realizable by a finite program on the original input.
-/
theorem stack_iff_framed_circuit (I : Parsed r u) (Q : Polynomial r u (digits q)) (T : Law q) :
    Stack r u T ↔ Fixed r (frame r u) T := by
  have E := forget I.fits
  have mid : Adaptive r u T ↔ Adaptive r (frame r u) T :=
    ⟨E.adaptive,I.prepare.adaptive⟩
  exact (adaptive_iff I Q T).trans (mid.trans (framed_iff I.fits (E.run Q) T))

/--
Apply the characterization to each choice of verifier guard, with the
width read from the query.
-/
theorem verifier_query_iff (c k : ℕ)
    (T : Law (AdaptiveVerifier.width (c := c) (k := k))) :
    Stack AdaptiveVerifier.size input T ↔
      Fixed AdaptiveVerifier.size (frame AdaptiveVerifier.size input) T := by
  obtain ⟨I,Q⟩ := parsed_query c k
  exact stack_iff_framed_circuit I ((poly_iff I.fits).mpr Q) T

/--
The first request of a statement source already carries the required size
information. Its encoding is identical on both sides.
-/
theorem source_request_iff (B : Source) (T : Law B.data) :
    Stack id request T ↔ Fixed id request T := by
  have Q := (poly_iff parsed_source.fits).mpr B.retained
  exact (adaptive_iff parsed_source Q T).trans (exact_iff source_framed Q T)

end
end OwfCommit.PrintedCircuit.Static.Dialogue
