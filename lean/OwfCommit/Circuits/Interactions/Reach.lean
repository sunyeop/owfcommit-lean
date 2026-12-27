import OwfCommit.Circuits.Participants.VerifierClock
import OwfCommit.Simulation.RoundSchedule.Traffic
import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTree

/-!
# The request lengths actually used by the honest interaction

The cap on the verifier's replies is a parameter of the circuit. The
bound on the other direction must follow from the honest protocol. The
five clauses below allow every state of every verifier from the start,
including malformed replies and aborted sessions.
-/
namespace OwfCommit.CircuitModel

open GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptiveVerifierProgram (History request)
open RoundScheduleTraffic (Table Small Guard)
open AdaptiveVerifierTree (fullMessage cycleMessage)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace NandVerifier
variable (A : NandVerifier) (P : BitProtocol) (U : ℕ → ℕ)

abbrev alphabetSize (J : Round) := (A.logic.denote.retime J.size).cap J.n

abbrev Saved (J : Round) (H : History J.h) :=
  Table (U J.n) (A.alphabetSize J) (P.rounds J.n) H

abbrev Partial (J : Round) (t : Transcript) :=
  Small (U J.n) (A.alphabetSize J) (P.rounds J.n) t

structure Covers : Prop where
  guard : ∀ n, Guard P n (U n)
  reply : ∀ (J : Round) (H : History J.h), A.Saved P U J H →
    ∀ (e : Fin (entries J.h)) t, A.Partial P U J t →
    ∀ b z, (request J H (.reply e.val t (P.send J.n b z t))).encode.length ≤ A.limit J.size
  challenge : ∀ (J : Round) (H : History J.h), A.Saved P U J H →
    (request J H .challenge).encode.length ≤ A.limit J.size
  abort : ∀ (J : Round) (H : History J.h), A.Saved P U J H →
    (request J H .abort).encode.length ≤ A.limit J.size
  cycle : ∀ (J : Round) (H : History J.h), A.Saved P U J H →
    ∀ C tapes, (request J H (.deliver (cycleMessage P J C tapes H))).encode.length ≤ A.limit J.size
  full : ∀ (J : Round) (H : History J.h), A.Saved P U J H →
    ∀ π C tapes, (request J H (.deliver (fullMessage P J π C tapes H))).encode.length ≤ A.limit J.size

end NandVerifier
end
end OwfCommit.CircuitModel
