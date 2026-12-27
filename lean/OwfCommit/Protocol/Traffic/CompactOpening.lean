import OwfCommit.Arguments.Provers.LocalOpening
import OwfCommit.Recording.Coverage.MarkedMass

/-! A classical public history can be stored in a different representation.
An adversary sees that history and its own control. The honest receiver keeps
its original coins and the two opening measurements run on its actual output. -/
namespace OwfCommit.CompactOpening
open ClassicalInteraction PrefixExecution ProverInstruments NativeSenderOpening
open NPLocalOpening
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open private OwfCommit.NativeSenderOpening.run_finite OwfCommit.NativeSenderOpening.abortTest from OwfCommit.Binding.NativeSenderOpening

structure Codec (H : Type) where
  pack : Transcript → H
  unpack : H → Transcript
  unpack_pack : ∀ t, unpack (pack t) = t

/-- A slot number is a local clock; silent slots send no public word. -/
def clocked {H : Type} (pack : Transcript → H) (unpack : ℕ → H → Transcript)
    (roundtrip : ∀ t, unpack t.length (pack t) = t) : Codec (ℕ × H) where
  pack t := (t.length,pack t)
  unpack h := unpack h.1 h.2
  unpack_pack := roundtrip

structure Sender (H : Type) where
  memory : ℕ
  output : ℕ
  Control : Type
  control : Control
  initial : State memory
  send : ℕ → H → Control → Action Control memory
  prepare : H → Control → OutputChannel.Channel memory output
  bit : H → Control → Fin output → Bool
  witness : H → Control → Fin output → Message
  distinguish : H → Control → Instrument Bool output

variable {H : Type} (E : Codec H) (A : Sender H) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)

/-- Run a compact sender against the ordinary receiver by translating only
its public input. All Kraus operations and outcome labels are its own. -/
def toWire : Circuit where
  memory := A.memory
  output := A.output
  Control := A.Control
  control := A.control
  initial := A.initial
  send j t := A.send j (E.pack t)
  prepare t := A.prepare (E.pack t)
  bit t := A.bit (E.pack t)
  witness t := A.witness (E.pack t)
  distinguish t := A.distinguish (E.pack t)

def ofWire (B : Circuit) : Sender H where
  memory := B.memory
  output := B.output
  Control := B.Control
  control := B.control
  initial := B.initial
  send j h := B.send j (E.unpack h)
  prepare h := B.prepare (E.unpack h)
  bit h := B.bit (E.unpack h)
  witness h := B.witness (E.unpack h)
  distinguish h := B.distinguish (E.unpack h)

@[simp] theorem toWire_ofWire (B : Circuit) : toWire E (ofWire E B) = B := by
  simp only [toWire,ofWire,E.unpack_pack]

structure At where
  tape : Bits (P.receiverCoins n)
  history : H
  control : A.Control
  state : State A.memory

local notation "B" => toWire E A
local notation "pos" => At A P n

def project (p : Position B P n) : pos := ⟨p.tape,E.pack p.transcript,p.control,p.state⟩

def receive (p : pos) : Option (Message × (A.Control × State A.memory)) → Option pos
  | none => none
  | some (m,c,σ) =>
    let t := E.unpack p.history
    let u := t ++ [(m,P.reply n p.tape t m)]
    if live u then some ⟨p.tape,E.pack u,c,σ⟩ else none

def experiment : Process pos where
  initial := (PMF.uniformOfFintype (Bits (P.receiverCoins n))).map fun r => ⟨r,E.pack [],A.control,A.initial⟩
  step j p := ((A.send j p.history p.control).run p.state).map (receive E A P n live p)

private theorem receive_project (p : Position B P n) (o : Option (Message × (A.Control × State A.memory))) :
    receive E A P n live (project E A P n p) o = (reply B P n live p o).map (project E A P n) := by
  rcases o with _ | ⟨w,c,σ⟩
  · rfl
  · simp only [receive,project,E.unpack_pack,reply,exchange]; split <;> rfl

theorem run (k : ℕ) : (experiment E A P n live).run k =
    ((process B P n live).run k).map (Option.map (project E A P n)) := by
  induction k with
  | zero =>
    simp only [Process.run,experiment,process,PMF.map_comp]
    rfl
  | succ k ih =>
    rw [Process.run,Process.run,ih,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | p
    · simp [Function.comp_apply,Process.advance,PMF.pure_map]
    · change ((A.send k _ _).run _).map _ = (((A.send k _ _).run _).map _).map _
      rw [PMF.map_comp]
      exact congrArg (PMF.map · _) (funext (receive_project E A P n live p))

local notation "μ" => (experiment E A P n live).run (P.rounds n)

private theorem finite : (μ).support.Finite := by
  rw [run,PMF.support_map]
  exact (OwfCommit.NativeSenderOpening.run_finite B P n live _).image _

def indexCompact : letI := (finite E A P n live).fintype; Fin (Fintype.card (μ).support) ≃ (μ).support :=
  letI := (finite E A P n live).fintype
  (Fintype.equivFin _).symm

/-- Filter by the public verifier, optionally measure the claimed bit,
then apply the sender's actual distinguishing measurement. -/
def outcome (measured : Bool) : Option pos → ℝ
  | none => 0
  | some p => armScore (readEffect (A.distinguish p.history p.control) true)
      (fun i => P.verify n (E.unpack p.history) (A.bit p.history p.control i) (A.witness p.history p.control i))
      (A.bit p.history p.control) measured ((A.prepare p.history p.control).apply p.state.density)

private theorem outcome_project (b : Bool) (o : Option (Position B P n)) :
    outcome E A P n b (o.map (project E A P n)) = OpeningMixture.score (endTest B P n o) P n b := by
  cases o with
  | none =>
    simp [outcome,endTest,OwfCommit.NativeSenderOpening.abortTest,OpeningMixture.score]
  | some p =>
    rw [← openingTest_score]
    simp [endTest,localTest,outcome,project,toWire,E.unpack_pack]

def score (measured : Bool) : ℝ := MarkedMass.mean μ (indexCompact E A P n live) (outcome E A P n measured)

theorem score_wire (b : Bool) : score E A P n live b = OpeningMixture.score (test B P n live) P n b := by
  rw [score,MarkedMass.mean_map _ (index B P n live) _ (run E A P n live (P.rounds n)),
    NativeSenderOpening.score_test]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (outcome_project E A P n b _)

def gap := score E A P n live false - score E A P n live true

theorem gap_wire : gap E A P n live = (test B P n live).signedGap P n := by
  rw [gap,score_wire,score_wire]
  rfl

theorem gap_ofWire (C : Circuit) : gap E (ofWire E C) P n live = (test C P n live).signedGap P n := by
  rw [gap_wire,toWire_ofWire]

end
end OwfCommit.CompactOpening
