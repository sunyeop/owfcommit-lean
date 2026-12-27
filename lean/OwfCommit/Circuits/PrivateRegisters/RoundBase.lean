import OwfCommit.Circuits.Participants.Verifier
import OwfCommit.Transcripts.Simulation.Full

/-!
# Disabled calls and equality of log blocks

A rejected query is independent of the private register. We compare
one matrix entry for each pair of log indices. The two private and
reference dimensions need not agree.
-/
namespace OwfCommit.PrivateDimension

open ClassicalInteraction
open CircuitModel (Interface)
open AdaptiveVerifierQuery (Query)
open TranscriptBridge (sector)

def Stops (A : Interface) (d : ℕ) : Prop :=
  ∀ q : Query, q.round.d = d → A.load q.round.size q.round.d q.encode = none

def SameBlock {d e r t m : ℕ} (a b : Fin d × Fin r) (x y : Fin e × Fin t)
    (σ : JointOperator (d*m) r) (τ : JointOperator (e*m) t) : Prop :=
  ∀ i j : Fin m, sector i j σ a b = sector i j τ x y

end OwfCommit.PrivateDimension
