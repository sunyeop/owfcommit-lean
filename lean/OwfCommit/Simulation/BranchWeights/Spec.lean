import OwfCommit.Simulation.RoundSchedule.Plan
import OwfCommit.Simulation.VerifierInput.Walk
import OwfCommit.Simulation.PhysicalWorkspace
import OwfCommit.Arguments.Graph.ProverResponseLaw

/-! Local physical realization of a fixed-length measured schedule. The
initialized private register and the final environment labels use the
canonical workspace coordinates. -/
namespace OwfCommit.SimulationBranchSpec

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open RoundSchedulePlan (Plan pad)
open VerifierInputWalk (Steps)
open MeasuredGateError (kraus)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {d c k : ℕ} (W : PhysicalWorkspace.Program d)

/-- Embed private indices with a fixed final workspace label. -/
def finish (label : Fin (2^W.bits)) : Fin d ↪ Fin (2^W.q) where
  toFun a := CanonicalFlagCoordinates.address (t := W.bits) (Nat.le_pow_clog Nat.one_lt_two d)
    (finProdFinEquiv (a,label))
  inj' := by
    intro a b eq
    exact (Prod.mk.inj (finProdFinEquiv.injective
      ((CanonicalFlagCoordinates.address (t := W.bits)
        (Nat.le_pow_clog Nat.one_lt_two d)).injective eq))).1

abbrev start : Fin d ↪ Fin (2^W.q) := finish W 0

/-- Only one-step column identities are required, including for idle slots.
The final label must retain every fine outcome through the last step. -/
structure Realization (P : Bits c → Plan d k) (t : ℕ) where
  f : Bits c → List (Bits k) → (Fin d ↪ Fin (2^W.q))
  labels : Bits c → List (Bits k) → Fin (2^W.bits)
  init : Steps W.q
  step : Fin t → Steps W.q
  done : Steps W.q
  forward_eq : W.forward = init ++ (List.finRange t).flatMap step ++ done
  start_eq : run init * ProverResponseLaw.insert (start W) =
    ∑ x : Bits c, (invSqrtTwo^c : ℂ) • ProverResponseLaw.insert (f x [])
  step_eq : ∀ (x : Bits c) (hist : List (Bits k)) (h : hist.length < t),
    run (step ⟨hist.length,h⟩) * ProverResponseLaw.insert (f x hist) =
      match (P x).word hist with
      | none => ProverResponseLaw.insert (f x (hist ++ [fun _ : Fin k => false]))
      | some V => ∑ i : Fin (2^V.env),
          ProverResponseLaw.insert (f x (hist ++ [pad k ((basis V.env).symm i)])) *
            kraus d (2^V.env) V.columns i
  done_eq : ∀ (x : Bits c) (hist : List (Bits k)), hist.length = t →
    run done * ProverResponseLaw.insert (f x hist) = ProverResponseLaw.insert (finish W (labels x hist))
  labels_inj : ∀ (x y : Bits c) (hist hist' : List (Bits k)),
    hist.length = t → hist'.length = t → labels x hist = labels y hist' →
      x = y ∧ hist = hist'
  flag : ∀ (x : Bits c) (hist : List (Bits k)), hist.length = t →
    (PermutationDecoder.binary W.bits).symm (labels x hist) ⟨0,W.positive⟩ = (P x).accept hist
  fits : ∀ (x : Bits c) (hist : List (Bits k)), hist.length < t →
    ∀ V, (P x).word hist = some V → V.env ≤ k

end
end OwfCommit.SimulationBranchSpec
