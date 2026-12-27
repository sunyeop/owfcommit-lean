import OwfCommit.Circuits.Interactions.InteractionCostTrace
import OwfCommit.Arguments.Graph.GraphInteraction

/-!
# Metering the actual graph interaction

A prover can halt partway through a bit exchange, midway through the
edge list or at the answer. The proofs recurse through the corresponding
PMF binds of the verifier. Receiver coins and the challenge remain hidden
from the sender action until the original protocol reveals its reply.
-/

namespace OwfCommit.CircuitInteractionCost

open GraphInteraction HamiltonianProtocol PrefixExecution

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

structure Packets (σ : Type) (h : ℕ) where
  send : ℕ → Edge h → Commitments h → Transcript → σ → Request
  answer : ℕ → Commitments h → Bool → σ → Request

namespace Packets

variable {σ : Type} {h : ℕ} (W : Packets σ h) (A : Prover σ h)
    (P : BitProtocol) (n j : ℕ)

def bits (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n)) :
    ∀ k t s, Trace (A.bitRounds P n j e earlier r k t s) k
  | 0, _, _ => Trace.skip _ _
  | k+1, t, s => by
    rw [Prover.bitRounds]
    refine ((Trace.once _ (W.send j e earlier t s)).bind (b := k) ?_).relax (by omega)
    rintro (_ | ⟨m,u⟩)
    · exact Trace.skip _ _
    · exact bits e earlier r k (t ++ [(m,P.reply n r t m)]) u

def edges : ∀ es t s, Trace (A.commitEdges P n j es t s) (es.length * P.rounds n)
  | [], _, _ => Trace.skip _ _
  | e :: es, t, s => by
    rw [Prover.commitEdges]
    refine ((Trace.skip _ 0).bind (b := P.rounds n + es.length * P.rounds n) ?_).relax ?_
    · intro r
      refine (W.bits A P n j e t r (P.rounds n) [] s).bind ?_
      rintro (_ | ⟨u,a⟩)
      · exact Trace.skip _ _
      · exact edges es (Function.update t e u) a
    · rw [List.length_cons,Nat.succ_mul]
      omega

variable (check : Commitments h → Bool → Message → Bool)

def answerRound (b : Bool) : ∀ z, Trace (A.openRound check j b z) 1
  | none => Trace.skip _ _
  | some (t,s) => Trace.once _ (W.answer j t b s)

def round (s : σ) :
    Trace (A.round P n check j s) ((edgeOrder h).length * P.rounds n + 1) := by
  unfold Prover.round Prover.commit
  refine (W.edges A P n j (edgeOrder h) (fun _ => []) s).bind ?_
  intro history
  exact ((Trace.skip _ 0).bind (b := 1)
    (fun b => W.answerRound A j check b history)).relax le_rfl

/-- Count the initial classical controller action, then the two nested
commit loops and the single challenge response in every repetition. -/
def execute (μ : PMF σ) (start : Request) (k : ℕ) :
    Trace ((A.process P n check μ).accepted k)
      (1 + k * ((edgeOrder h).length * P.rounds n + 1)) :=
  (Trace.run (A.process P n check μ) (Trace.once μ start)
    (fun j s => W.round A P n j check s) k).map Option.isSome

end Packets
end
end OwfCommit.CircuitInteractionCost
