import OwfCommit.Strings.Arm
import OwfCommit.Strings.Controller
import OwfCommit.Strings.Boot
import OwfCommit.Arguments.Implementation.Reserve
import OwfCommit.Arguments.Provers.StreamGraphScore

/-!
# State at a selected session boundary

The bit sender samples a position and simulates the preceding sessions.
During the selected interaction its controller receives the public
transcript and private classical control word. The receiver's random tape
is hidden from these commands.
-/
namespace OwfCommit.StringCommitment

open ProverInstruments (State)
open SharedOpeningProgram (Hardware sourcePhysical)
open ArgumentImplementationCode (Block)
open ArgumentImplementationPad (extend)
open ArgumentImplementationPhysical (circuit)
open ArgumentImplementationOutside (terminal)
open SharedOpening (blankState)
open NPStreamRounds (pair)
open NPStreamGraphScore (scoreMean)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2300

variable {m : ℕ → ℕ} (P : BitProtocol) (A : Sender m) (n : ℕ)

/-- Each outgoing message fits the sender's bound and each incoming reply
can arise on some receiver tape and local history. Consistency of the
whole transcript with one tape is unnecessary here. -/
def Traffic (h : Transcript) : Prop :=
  ∀ z ∈ h, z.1.length ≤ A.cap n ∧ ∃ r t, z.2 = P.reply n r t z.1

def Legal (x : Row) : Prop := Traffic P A n x.1 ∧ x.2.length ≤ A.cap n

/-- State after `j` rounds at position `i`. The completed sessions and
current session have separate transcripts, so the bit verifier sees only
its own exchanges. -/
structure Cut (j : ℕ) where
  i : Fin (m n)
  x : Row
  t : Transcript
  len : x.1.length = i.val * P.rounds n
  len_t : t.length = j
  past : Legal P A n x
  now : Traffic P A n t

structure Middle where
  n : ℕ
  j : ℕ
  pos : 0 < j
  lt : j < P.rounds n
  q : Cut P A n j

structure End where
  n : ℕ
  q : Cut P A n (P.rounds n)

variable {P A n} {j : ℕ}

def Cut.bytes (q : Cut P A n j) := pack q.i.val q.x
def Cut.history (q : Cut P A n j) := q.x.1 ++ q.t

abbrev Memory (A : Sender m) (n : ℕ) := State (2^A.width n)
abbrev Result (A : Sender m) (n : ℕ) := Row × Memory A n

variable (P A n)

/-- Joint distribution of the committed history and private state. -/
def committed : PMF (Result A n) :=
  (many P A n initial (m n)).run (m n * sessionSteps P n) (blankState 0)

def start (k : ℕ) :=
  (((samplePositionAndSend P A n).run (ticks P n m) (blankState 0)).map (NPStreamRounds.read pair)).map
    (Option.map fun (w,c,ρ) => (w,c,extend (A.width n) k ρ))

def step (k : ℕ) {j : ℕ} (q : Cut P A n j) (ρ : Memory A n) :=
  ((issue P A n q.history q.x.2).run 1 ρ).map fun y =>
    some (y.1.1,pack q.i.val (q.x.1,y.1.2),extend (A.width n) k y.2)

/-- Continue from the retained state after the selected session. Average
the coordinate opening score over the locally simulated suffix. -/
def after (q : Cut P A n (P.rounds n)) (ρ : Memory A n) (b : Bool) : ℝ :=
  scoreMean ((rest P A n q.i.val q.x q.t).run ((m n - (q.i.val+1))*sessionSteps P n) ρ)
    (fun y => (arm P A n y.1 q.i).score P n q.t b y.2.density)

/-- The controller interfaces are pointwise on all admitted rows. -/
structure Implements (B : Hardware) (k : ℕ) (seed : Block (A.width n+k)) : Prop where
  source : sourcePhysical B n = ⟨A.width n + k,seed.word⟩
  first : let C := circuit B n ⟨A.width n+k,seed.word⟩
          (C.send 0 [] []).run C.initial = start P A n k
  send : ∀ {j} (q : Cut P A n j), 0 < j → j < P.rounds n → ∀ ρ : Memory A n,
    let C := circuit B n ⟨A.width n+k,seed.word⟩
    (C.send j q.t q.bytes).run (extend (A.width n) k ρ) = step P A n k q ρ
  finish : ∀ (q : Cut P A n (P.rounds n)) (ρ : Memory A n) (b : Bool),
    OpeningMixture.score (terminal B n (2^(A.width n+k)) q.t q.bytes
      (extend (A.width n) k ρ)) P n b = after P A n q ρ b

end
end OwfCommit.StringCommitment
