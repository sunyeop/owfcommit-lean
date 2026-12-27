import OwfCommit.Circuits.Interactions.ContinuationAction
import OwfCommit.Circuits.GateLists.Alphabet

/-!
# A verifier specified by one action per classical query

The message capacity is a bound on actual replies. The actions have no
register for the transcript. The wire logic supplies the current prefix,
including the incoming commitment message, and threads the retained state.
The last action, on abort or delivery, discards the classical report.
-/
namespace OwfCommit.CircuitContinuation

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition MatrixGuess ProverInstruments VerifiedSimulation
open AdaptiveVerifierQuery
open AdaptiveVerifierProgram (History request challengeBit)
open CircuitModel (Interface)
open CircuitAlphabet (erase)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

structure Verifier where
  cap : ℕ → ℕ
  act : ∀ q : Query, Action Message q.round.d
  bound : ∀ q i {m c : Message}, (act q).report i = some (m,c) → m.length ≤ cap q.round.size

def Matches (V : Verifier) (I : Interface) : Prop :=
  ∀ q, Equivalent (V.act q) (I.act q.round.size q.round.d q.encode)

namespace Verifier
variable (V : Verifier)

abbrev messages (n : ℕ) := ActiveVerifier.words (V.cap n)

abbrev Reply (q : Query) := Option (↥(V.messages q.round.size))

def labelReply (q : Query) (i : Fin (V.act q).outcomes) : V.Reply q :=
  match h : (V.act q).report i with
  | none => none
  | some (m,_) => some ⟨m,ActiveVerifier.mem_words (V.bound q i h)⟩

theorem label_erase (q : Query) (i : Fin (V.act q).outcomes) :
    erase (V.labelReply q i) = ((V.act q).report i).map Prod.fst := by
  unfold labelReply
  split <;> simp [erase, *]

def reply (q : Query) : Instrument (V.Reply q) q.round.d :=
  Interface.post (V.act q) (V.labelReply q)

def challenge (q : Query) : Instrument (Option Bool) q.round.d :=
  Interface.post (V.act q) (challengeBit ∘ (V.act q).report)

def terminal (q : Query) : Instrument Unit q.round.d :=
  Interface.post (V.act q) (fun _ => ())

def step (J : Round) (hist : History J.h) (edge : Fin (entries J.h)) :
    MatrixSessionHybrid.Step J.d where
  messages := V.messages J.size
  instrument current incoming := V.reply (request J hist (.reply edge.val current incoming))

def wire (P : BitProtocol) (J : Round) : WireLogic P J.n J.h J.d where
  pre := {
    History := History J.h
    start := History.start J.h
    step := fun i hist => V.step J hist i
    advance := fun i hist trace => hist.advance i (CompactReceiver.ordinary (P.rounds J.n) trace)
    challenge := fun hist => V.challenge (request J hist .challenge) }
  commitments := History.commitments
  deliver := fun hist response => V.terminal (request J hist (.deliver response))
  abortView := fun hist => V.terminal (request J hist .abort)

end Verifier

def programs : NativePrograms where
  Verifier := Verifier
  round V P n h g d i := V.wire P ⟨n,h,g,d,i⟩

end
end OwfCommit.CircuitContinuation
