import OwfCommit.Circuits.GateLists.Controller
import OwfCommit.Arguments.Verifiers.InputSizedVerifier

/-!
# The verifier at a public round size

The four operations use the same retained memory. A reply is computed after
the current incoming commitment message. Delivery and abort both perform a
last quantum operation and discard its fresh environment.
-/
namespace OwfCommit.CircuitModel

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition Matrix MatrixGuess ProverInstruments VerifiedSimulation
open AdaptiveVerifierQuery
open AdaptiveVerifierProgram (History request challengeBit)
open SharedOpening (decodeReport decodeReport_length)
open SharedOpeningProgram (Hardware adaptive)
open InputSizedVerifier (reclock)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

namespace Interface
variable (A : Interface)

def retime (s : ℕ) : Interface where
  source := A.source
  cap n := (A.cap s - 1 + 1) * (n+1)^0
  load _ := A.load s
  read _ := A.read s
  bound n w := by
    rw [pow_zero,Nat.mul_one]
    have := A.bound s w
    omega

abbrev messages (n : ℕ) := ActiveVerifier.words (A.cap n)

def measure (q : Query) (B : Port q.round.d) : Action Message q.round.d :=
  A.actOn q.round.n q.encode (B,true)

theorem reply_bound (q : Query) (B : Port q.round.d)
    (i : Fin (A.measure q B).outcomes) {m c : Message}
    (reported : (A.measure q B).report i = some (m,c)) :
    m.length ≤ A.cap q.round.n :=
  (Nat.le_add_right m.length c.length).trans ((decodeReport_length reported).trans
    (A.bound q.round.n _))

def labelReply (q : Query) (B : Port q.round.d) (i : Fin (A.measure q B).outcomes) :
    Option (↥(A.messages q.round.n)) :=
  match h : (A.measure q B).report i with
  | none => none
  | some (m,_) => some ⟨m,ActiveVerifier.mem_words (A.reply_bound q B i h)⟩

def post {Ω : Type} [Fintype Ω] {d : ℕ} (S : Action Message d) (f : Fin S.outcomes → Ω) :
    Instrument Ω d := thenBranch S.instrument fun i => sample (PMF.pure (f i)) d

def reply (q : Query) : Instrument (Option (↥(A.messages q.round.n))) q.round.d :=
  match A.load q.round.n q.round.d q.encode with
  | none => sample (PMF.pure none) q.round.d
  | some B => post (A.measure q B) (A.labelReply q B)

def challenge (q : Query) : Instrument (Option Bool) q.round.d :=
  match A.load q.round.n q.round.d q.encode with
  | none => sample (PMF.pure none) q.round.d
  | some B => post (A.measure q B) (challengeBit ∘ (A.measure q B).report)

def terminal (q : Query) : Instrument Unit q.round.d :=
  match A.load q.round.n q.round.d q.encode with
  | none => SequentialVerifier.identity q.round.d
  | some B =>
    { rank := fun _ => B.discard.rank
      kraus := fun _ => B.discard.kraus
      complete := by simpa only [Fintype.sum_unique] using B.discard.complete }

def step (J : Round) (hist : History J.h) (edge : Fin (entries J.h)) :
    MatrixSessionHybrid.Step J.d where
  messages := A.messages J.n
  instrument current incoming := A.reply (request J hist (.reply edge.val current incoming))

def wire (P : BitProtocol) (J : Round) : WireLogic P J.n J.h J.d where
  pre := {
    History := History J.h
    start := History.start J.h
    step := fun i hist => A.step J hist i
    advance := fun i hist trace => hist.advance i (CompactReceiver.ordinary (P.rounds J.n) trace)
    challenge := fun hist => A.challenge (request J hist .challenge) }
  commitments := History.commitments
  deliver := fun hist response => A.terminal (request J hist (.deliver response))
  abortView := fun hist => A.terminal (request J hist .abort)

def verifier (P : BitProtocol) (J : Round) : WireLogic P J.n J.h J.d :=
  (A.retime J.size).wire P J

end Interface

variable (M : Hardware)
open AdaptiveVerifierProgram (load)

theorem machine_reply (q : Query) :
    (machine M).reply q = AdaptiveVerifierProgram.reply M q := by
  unfold Interface.reply AdaptiveVerifierProgram.reply
  have h : (machine M).load q.round.n q.round.d q.encode = (load M q).map physical := rfl
  rw [h]
  cases load M q <;> rfl

theorem machine_challenge (q : Query) :
    (machine M).challenge q = AdaptiveVerifierProgram.challenge M q := by
  unfold Interface.challenge AdaptiveVerifierProgram.challenge
  have h : (machine M).load q.round.n q.round.d q.encode = (load M q).map physical := rfl
  rw [h]
  cases load M q <;> rfl

theorem machine_terminal (q : Query) :
    (machine M).terminal q = AdaptiveVerifierProgram.terminal M q := by
  unfold Interface.terminal AdaptiveVerifierProgram.terminal
  have h : (machine M).load q.round.n q.round.d q.encode = (load M q).map physical := rfl
  rw [h]
  cases load M q <;> rfl

theorem machine_wire (P : BitProtocol) (J : Round) :
    (machine M).wire P J = AdaptiveVerifierProgram.wire M P J := by
  have steps : (machine M).step J = AdaptiveVerifierProgram.edgeStep M J := by
    funext hist edge
    unfold Interface.step
    simp only [machine_reply]
    rfl
  have choose : (fun hist => (machine M).challenge (request J hist .challenge)) =
      (fun hist => AdaptiveVerifierProgram.challenge M (request J hist .challenge)) :=
    funext fun hist => machine_challenge M _
  unfold Interface.wire
  rw [steps,choose]
  simp only [machine_terminal]
  rfl

private theorem retime_eq (s : ℕ) :
    (machine M).retime s =
      {machine (reclock M s) with source := (machine M).source} := by
  refine interface_ext rfl rfl ?_ ?_
  · funext n d w
    simp only [Interface.retime,machine,adaptive,InputSizedVerifier.gate_run]
  · funext n w
    change (SharedOpening.observe (SenderMachine.observer M) s (true::w)).val =
      (SharedOpening.observe (SenderMachine.observer (reclock M s)) n (true::w)).val
    rw [observed,observed,InputSizedVerifier.observer_run]

theorem machine_verifier (P : BitProtocol) (J : Round) :
    (machine M).verifier P J =
      InputSizedVerifier.native.round M P J.n J.h J.graph J.d J.i := by
  rw [Interface.verifier,retime_eq]
  exact machine_wire (reclock M J.size) P J

def verifiers : NativePrograms where
  Verifier := Controller
  round A P n h G d i := A.denote.verifier P ⟨n,h,G,d,i⟩

theorem verifier_eq (A : Controller) (P : BitProtocol) (J : Round) :
    verifiers.round A P J.n J.h J.graph J.d J.i =
      InputSizedVerifier.native.round A.compile P J.n J.h J.graph J.d J.i := by
  change A.denote.verifier P J = _
  rw [A.exact_interface,machine_verifier]

end
end OwfCommit.CircuitModel
