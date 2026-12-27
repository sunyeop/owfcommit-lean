import OwfCommit.Circuits.Transcript.Action
import OwfCommit.Circuits.Transcript.QuerySize
import OwfCommit.Circuits.Interactions.ContinuationWatchReply
import OwfCommit.Circuits.Frontier.Log
import OwfCommit.Transcripts.Simulation.TerminalReach
import OwfCommit.Transcripts.Simulation.TerminalSequence

/-!
# Required calls and their observed wire outcomes

The per-round hypothesis is local to the original round, including its
index. It only covers requests up to a stated length. All reply and
challenge calls preserve the attached label. Both terminal calls update
it from the entire terminal request. A failed load has its ordinary
abort report and retains the whole private register.
-/
namespace OwfCommit.TranscriptCircuit

open ClassicalInteraction InstrumentComposition
open GuessCircuitCost (Round)
open CircuitModel (Interface Port)
open FrontierCircuit (Device)
open AdaptiveVerifierProgram (History request challengeBit)
open AdaptiveVerifierQuery (Query Phase)
open CircuitAlphabet (erase post_then label_erase)
open CircuitContinuation (follow idle_eq idle_follow read_branch discard_branch)
open CircuitContinuation.Watch (branchAt)
open TranscriptBridge (attach)
open TranscriptBridge.Terminal (Write)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 2300

def wider (k : ℕ) (J : Round) : Round := { J with d := J.d * 2^k }

def update {m : ℕ} (w : Write m) (ph : Phase) (u : Message) : Fin m → Fin m :=
  match ph with
  | .deliver _ | .abort => w u
  | _ => id

def Records (A B : Device) (J : Round) (k : ℕ) (w : Write (2^k)) (L : ℕ) : Prop :=
  ∀ (hist : History J.h) (ph : Phase), (request J hist ph).encode.length ≤ L →
    Attaches (A.denote.act J.size J.d (request J hist ph).encode)
      (B.denote.act (wider k J).size (J.d * 2^k) (enlarge k (request J hist ph)).encode)
      (update w ph (request J hist ph).encode)

namespace Wire

open private OwfCommit.ActiveVerifier.pure_branch
  OwfCommit.ActiveVerifier.then_pure from OwfCommit.Arguments.Verifiers.ActiveVerifier

variable {k r : ℕ} (A : Interface) (q : Query)

private theorem success (W : Port q.round.d)
    (load : A.load q.round.n q.round.d q.encode = some W) :
    A.act q.round.n q.round.d q.encode = A.measure q W := by
  rw [Interface.act,Interface.select,load]
  rfl

theorem reply_follow (x : Option Message) (ρ : JointOperator q.round.d r) :
    branchAt (A.reply q) x ρ =
      follow (A.act q.round.n q.round.d q.encode)
        (fun y σ => if y.map Prod.fst = x then σ else 0) ρ := by
  let L := fun a : Option (↥(A.messages q.round.n)) =>
    sample (PMF.pure (decide (erase a = x))) q.round.d
  have eq : branchAt (A.reply q) x ρ = (thenBranch (A.reply q) L).branch true ρ := by
    simp [L,branchAt,thenBranch_branch,OwfCommit.ActiveVerifier.pure_branch]
  rw [eq]
  unfold Interface.reply
  cases e : A.load q.round.n q.round.d q.encode with
  | none =>
    rw [OwfCommit.ActiveVerifier.then_pure,idle_eq A _ _ _ e,idle_follow]
    simp [L,OwfCommit.ActiveVerifier.pure_branch,erase]
  | some W =>
    rw [post_then,success A q W e]
    simp [L,follow,OwfCommit.ActiveVerifier.pure_branch,label_erase]

theorem challenge_follow (c : Option Bool) (ρ : JointOperator q.round.d r) :
    (A.challenge q).branch c ρ =
      follow (A.act q.round.n q.round.d q.encode)
        (fun y σ => if c = challengeBit y then σ else 0) ρ := by
  unfold Interface.challenge
  cases e : A.load q.round.n q.round.d q.encode with
  | none =>
    rw [idle_eq A _ _ _ e,idle_follow,OwfCommit.ActiveVerifier.pure_branch]
    rfl
  | some W =>
    rw [success A q W e,read_branch]

theorem terminal_follow (ρ : JointOperator q.round.d r) :
    (A.terminal q).branch () ρ =
      follow (A.act q.round.n q.round.d q.encode) (fun _ σ => σ) ρ := by
  unfold Interface.terminal
  cases e : A.load q.round.n q.round.d q.encode with
  | none =>
    rw [idle_eq A _ _ _ e,idle_follow,SequentialVerifier.identity_branch]
  | some W =>
    rw [success A q W e]
    exact (discard_branch W _ ρ).symm

variable {A q} {B : Interface} {f : Fin (2^k) → Fin (2^k)}
  (same : Attaches (A.act q.round.n q.round.d q.encode)
    (B.act q.round.n (q.round.d * 2^k) (enlarge k q).encode) f)
  (a : Fin (2^k)) (ρ : JointOperator q.round.d r)

include same

theorem reply (x : Option Message) :
    branchAt (B.reply (enlarge k q)) x (attach a ρ) =
      attach (f a) (branchAt (A.reply q) x ρ) := by
  rw [reply_follow,reply_follow]
  apply Attaches.post same a (f a) ρ
  · intro y; simp
  · intro y σ; split <;> simp [attach]

theorem challenge (c : Option Bool) :
    (B.challenge (enlarge k q)).branch c (attach a ρ) =
      attach (f a) ((A.challenge q).branch c ρ) := by
  rw [challenge_follow,challenge_follow]
  apply Attaches.post same a (f a) ρ
  · intro y; simp
  · intro y σ; split <;> simp [attach]

theorem terminal :
    (B.terminal (enlarge k q)).branch () (attach a ρ) =
      attach (f a) ((A.terminal q).branch () ρ) := by
  rw [terminal_follow,terminal_follow]
  exact Attaches.post same a (f a) ρ _ _ (fun _ => rfl) (fun _ _ => rfl)

end Wire
end
end OwfCommit.TranscriptCircuit
