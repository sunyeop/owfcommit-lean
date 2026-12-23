import V19AdaptiveVerifierQuery
import V19ActiveVerifier
import V19TrafficArgument
import V19UniformSender

/-! A wire verifier consists of two fixed finite machines. For each public
request the first emits a gate block on retained private memory and fresh
ancillas. The second reads the measured environment of a reply or challenge
operation. Delivery and abort execute their own words and discard the fresh
environment. The private input may be entangled with an external reference. -/
namespace OwfCommit.V19AdaptiveVerifierProgram

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol
open InstrumentComposition Matrix MatrixGuess ProverInstruments VerifiedSimulation
open V19AdaptiveVerifierQuery V19SharedOpening
open scoped BigOperators Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev Program := V19UniformSender.Program

structure History (h : ℕ) where
  commitments : Commitments h
  stopped : Option (ℕ × Message)

def History.start (h : ℕ) : History h := ⟨fun _ => [],none⟩

def History.advance {h : ℕ} (old : History h) (edge : Fin (entries h))
    (observed : Transcript × Option Message) : History h :=
  ⟨Function.update old.commitments ((edgeOrder h).get edge) observed.1,
    old.stopped.or (observed.2.map fun message => (edge.val,message))⟩

@[simp] theorem History.advance_commitment {h : ℕ} (old : History h) (edge : Fin (entries h))
    (observed : Transcript × Option Message) :
    (old.advance edge observed).commitments ((edgeOrder h).get edge) = observed.1 := by
  simp [History.advance]

@[simp] theorem History.advance_abort {h : ℕ} (old : History h) (edge : Fin (entries h))
    (t : Transcript) (m : Message) (live : old.stopped = none) :
    (old.advance edge (t,some m)).stopped = some (edge.val,m) := by
  simp [History.advance,live]

def request (J : Round) (history : History J.h) (phase : Phase) : Query :=
  ⟨J,history.commitments,history.stopped,phase⟩

/-- A block is admitted on a power-of-two retained dimension, with enough
wires for that memory. The same two tables run for all dimensions and rounds. -/
def load (A : Program) (q : Query) : Option (Word q.round.d q.round.d) :=
  V19SharedOpeningProgram.adaptive A q.round.n q.round.d q.encode

theorem load_size (A : Program) (q : Query) {W : Word q.round.d q.round.d} (ready : load A q = some W) :
    W.env + W.gates.length ≤ A.gates.fuel q.round.n :=
  V19SharedOpeningProgram.adaptive_size A q.round.n q.round.d q.encode ready

theorem load_supported (A : Program) (q : Query) {W : Word q.round.d q.round.d}
    (ready : load A q = some W) : 2 ^ Nat.clog 2 q.round.d = q.round.d := by
  by_contra unsupported
  unfold load V19SharedOpeningProgram.adaptive at ready
  cases emitted : A.gates.run q.round.n q.encode with
  | none => simp [emitted] at ready
  | some out =>
    cases parsed : V19GateStream.decode out.output <;> simp_all

def measure (A : Program) (q : Query) (W : Word q.round.d q.round.d) : Action Message q.round.d :=
  W.send (V19UniformSender.observer A) q.round.n (true::q.encode)

abbrev bound (A : Program) (n : ℕ) : ℕ := (V19UniformSender.observer A).fuel n

theorem report_width (A : Program) (q : Query) (W : Word q.round.d q.round.d)
    (i : Fin (measure A q W).outcomes) {message rest : Message}
    (reported : (measure A q W).report i = some (message,rest)) : message.length ≤ bound A q.round.n :=
  (W.send_length (V19UniformSender.observer A) q.round.n (true::q.encode) i reported).1

abbrev alphabet (A : Program) (n : ℕ) : Finset Message := V19ActiveVerifier.words (bound A n)

private def replyLabel (A : Program) (q : Query) (W : Word q.round.d q.round.d)
    (i : Fin (measure A q W).outcomes) : Option (↥(alphabet A q.round.n)) :=
  match result : (measure A q W).report i with
  | none => none
  | some (m,_) => some ⟨m,V19ActiveVerifier.mem_words (report_width A q W i result)⟩

/-- A challenge is a single reported bit. Missing and malformed observer
reports abort. The unused second report field is available to the observer
format, while private state persists in the retained quantum register. -/
def challengeBit : Option (Message × Message) → Option Bool
  | some ([b],_) => some b
  | _ => none

private def observed {Ω : Type} [Fintype Ω] {d : ℕ} (S : Action Message d)
    (label : Fin S.outcomes → Ω) : Instrument Ω d :=
  thenBranch S.instrument fun i => sample (PMF.pure (label i)) d

private theorem observed_branch {Ω : Type} [Fintype Ω] [DecidableEq Ω] {d r : ℕ} (S : Action Message d)
    (label : Fin S.outcomes → Ω) (x : Ω) (ρ : JointOperator d r) :
    (observed S label).branch x ρ = ∑ i, if x = label i then S.instrument.branch i ρ else 0 := by
  rw [observed,thenBranch_branch]
  apply Finset.sum_congr rfl
  intro i _
  rw [sample_branch]
  by_cases selected : x = label i <;> simp [PMF.pure_apply,selected]

/-- A reply uses the observed first report field. Rejected gate queries
abort immediately and retain the incoming private state. -/
def reply (A : Program) (q : Query) : Instrument (Option (↥(alphabet A q.round.n))) q.round.d :=
  match load A q with
  | none => sample (PMF.pure none) q.round.d
  | some W => observed (measure A q W) (replyLabel A q W)

def challenge (A : Program) (q : Query) : Instrument (Option Bool) q.round.d :=
  match load A q with
  | none => sample (PMF.pure none) q.round.d
  | some W => observed (measure A q W) (challengeBit ∘ (measure A q W).report)

/-- Observe no further public output after response delivery or abort.
The retained register is the output of the selected finite gate block. -/
def terminal (A : Program) (q : Query) : Instrument Unit q.round.d :=
  match load A q with
  | none => SequentialVerifier.identity q.round.d
  | some W =>
    { rank := fun _ => W.discard.rank
      kraus := fun _ => W.discard.kraus
      complete := by simpa only [Fintype.sum_unique] using W.discard.complete }

theorem reply_branch (A : Program) (q : Query) {W : Word q.round.d q.round.d} (ready : load A q = some W)
    {r : ℕ} (ρ : JointOperator q.round.d r) (x : Option (↥(alphabet A q.round.n))) :
    (reply A q).branch x ρ = ∑ i : Fin (measure A q W).outcomes,
      if x.map Subtype.val = ((measure A q W).report i).map Prod.fst then
        (measure A q W).instrument.branch i ρ else 0 := by
  rw [reply,ready,observed_branch]
  apply Finset.sum_congr rfl
  intro i _
  have label : (replyLabel A q W i).map Subtype.val = ((measure A q W).report i).map Prod.fst := by
    unfold replyLabel
    split <;> simp_all
  rw [← label]
  have injective : Function.Injective (Option.map (Subtype.val : ↥(alphabet A q.round.n) → Message)) := by
    intro a b same
    cases a <;> cases b <;> simp_all
  simp only [injective.eq_iff]

theorem challenge_branch (A : Program) (q : Query) {W : Word q.round.d q.round.d} (ready : load A q = some W)
    {r : ℕ} (ρ : JointOperator q.round.d r) (x : Option Bool) :
    (challenge A q).branch x ρ = ∑ i : Fin (measure A q W).outcomes,
      if x = challengeBit ((measure A q W).report i) then (measure A q W).instrument.branch i ρ else 0 := by
  rw [challenge,ready,observed_branch]
  rfl

theorem terminal_branch (A : Program) (q : Query) {W : Word q.round.d q.round.d} (ready : load A q = some W)
    {r : ℕ} (ρ : JointOperator q.round.d r) :
    (terminal A q).branch () ρ = ∑ i : Fin W.discard.rank,
      let K := extendReference q.round.d r (W.discard.kraus i)
      K*ρ*Kᴴ := by
  rw [terminal,ready]
  rfl

theorem refused (A : Program) (q : Query) (bad : load A q = none)
    {r : ℕ} (ρ : JointOperator q.round.d r) :
    (reply A q).branch none ρ = ρ ∧ (challenge A q).branch none ρ = ρ ∧
      (terminal A q).branch () ρ = ρ := by
  simp [reply,challenge,terminal,bad,sample_branch,PMF.pure_apply]

def edgeStep (A : Program) (J : Round) (hist : History J.h) (edge : Fin (entries J.h)) :
    MatrixSessionHybrid.Step J.d where
  messages := alphabet A J.n
  instrument current incoming := reply A (request J hist (.reply edge.val current incoming))

/-- Interpret all four stages on the same retained memory. Earlier
transcripts are indexed in edge order. The failing incoming commitment
message, when present, is passed to the abort operation. -/
def wire (A : Program) (P : BitProtocol) (J : Round) : VerifiedSimulation.WireLogic P J.n J.h J.d where
  pre := {
    History := History J.h
    start := History.start J.h
    step := fun i hist => edgeStep A J hist i
    advance := fun i hist trace => hist.advance i (V19CompactReceiver.ordinary (P.rounds J.n) trace)
    challenge := fun hist => challenge A (request J hist .challenge) }
  commitments := History.commitments
  deliver := fun hist response => terminal A (request J hist (.deliver response))
  abortView := fun hist => terminal A (request J hist .abort)

def native : NativePrograms where
  Verifier := Program
  round A P n h G d i := wire A P ⟨n,h,G,d,i⟩

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : V19PublicKey.Index F) (f : FunctionFamily d)

def compactPrograms : V19TrafficArgument.Verifiers :=
  V19CompactVerifier.Programs.ofWire (V19TrafficCalendar.codec I.wire f)
    (V19TrafficArgument.incoming I f) native

@[simp] theorem compact_toWire :
    (compactPrograms I f).toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f) = native :=
  V19CompactVerifier.Programs.toWire_ofWire _ _ _

/-- For a fixed program the compact adapter preserves its entire matched
instrument. This form keeps the verifier program's type fixed. -/
theorem compact_matched (A : Program) (P : BitProtocol) (J : Round) :
    (((compactPrograms I f).toWire (V19TrafficCalendar.codec I.wire f) (V19TrafficArgument.incoming I f)).matchedInstrument
      A P J.n J.h J.graph J.d J.i) = native.matchedInstrument A P J.n J.h J.graph J.d J.i :=
  congrArg (fun W : VerifiedSimulation.WireLogic P J.n J.h J.d => (W.replies J.graph).samplerInstrument J.graph)
    (V19CompactVerifier.WireLogic.toWire_ofWire (V19TrafficCalendar.codec I.wire f J.n)
      (V19TrafficArgument.incoming I f J.n) (wire A P J))

end
end OwfCommit.V19AdaptiveVerifierProgram
