import OwfCommit.Protocol.Traffic.CompactPrograms
import OwfCommit.Protocol.Traffic.TrafficCalendar
import OwfCommit.Protocol.PublicTheorem
import OwfCommit.Arguments.OperationalArgument
import OwfCommit.Arguments.Permutations.PermutationDecoder

/-! The honest graph prover keeps a compact history for each edge and
reads it when preparing the response for the verifier's actual challenge. -/
namespace OwfCommit.CompactCompleteness

open ArgumentReduction HamiltonianProtocol SequentialSoundness

structure Record (H : Type) (h : ℕ) where
  commitments : Edge h → H
  challenge : Bool
  answer : Message

variable {H : ℕ → Type} (E : ∀ n, CompactOpening.Codec (H n)) (P : BitProtocol)
variable {h : ℕ}

def commitments (n : ℕ) (G : Graph h) (tapes : RoundTapes P n h) : Edge h → H n :=
  fun e => CompactPrograms.honest E P n (relabelGraph tapes.permutation G e)
    (tapes.sender e) (tapes.receiver e)

@[simp] theorem unpack_commitment (n : ℕ) (G : Graph h) (tapes : RoundTapes P n h) (e : Edge h) :
    (E n).unpack (commitments E P n G tapes e) =
      honestCommit P n G tapes.permutation tapes.sender tapes.receiver e := by
  rw [commitments, CompactPrograms.honest_wire, (E n).unpack_pack]
  rfl

/-- The same edge records feed either response. Only openings requested by
the actual challenge are included in the emitted response word. -/
def answer (n : ℕ) (G : Graph h) (C : Cycle h) (tapes : RoundTapes P n h)
    (ts : Edge h → H n) : Bool → Response h
  | false => .full ⟨tapes.permutation, fun e => P.openBit n (relabelGraph tapes.permutation G e)
      (tapes.sender e) ((E n).unpack (ts e))⟩
  | true => .cycle ⟨relabelCycle tapes.permutation C, fun e =>
      P.openBit n true (tapes.sender e.val) ((E n).unpack (ts e.val))⟩

def round (n : ℕ) (G : Graph h) (C : Cycle h) (tapes : RoundTapes P n h)
    (challenge : Bool) : Record (H n) h :=
  let ts := commitments E P n G tapes
  ⟨ts,challenge,GraphWire.encode (answer E P n G C tapes ts challenge)⟩

@[simp] theorem round_answer (n : ℕ) (G : Graph h) (C : Cycle h) (tapes : RoundTapes P n h)
    (challenge : Bool) : (round E P n G C tapes challenge).answer =
      WireSoundness.encodeAnswer (honestRound P n G C tapes challenge).response := by
  cases challenge <;> simp [round, answer, honestRound, WireSoundness.encodeAnswer,
    honestFullResponse, honestCycleResponse]

def checkRound (n : ℕ) (G : Graph h) (r : Record (H n) h) : Bool :=
  GraphWire.checkWire P n G ((E n).unpack ∘ r.commitments) r.challenge r.answer

theorem checkRound_round (n : ℕ) (G : Graph h) (C : Cycle h) (tapes : RoundTapes P n h)
    (challenge : Bool) : checkRound E P n G (round E P n G C tapes challenge) =
      (honestRound P n G C tapes challenge).accepts P n G := by
  have unpack : (E n).unpack ∘ (round E P n G C tapes challenge).commitments =
      (honestRound P n G C tapes challenge).commitments :=
    funext (unpack_commitment E P n G tapes)
  rw [checkRound, unpack, round_answer, WireSoundness.check_encodeAnswer]
  rfl

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)

/-- The witness translator chooses the actual cycle. Each repetition uses
its own permutation, sender and receiver tapes indexed by edge, and challenge. -/
def run (n : ℕ) (x w : Message) {k : ℕ}
    (tapes : Fin k → RoundTapes P n (D.target n x).vertices) (challenges : Fin k → Bool) :
    Option (Fin k → Record (H n) (D.target n x).vertices) :=
  (D.translate n x w).map fun order => fun i =>
    round E P n (D.target n x).graph (orderedCycle order) (tapes i) (challenges i)

def checkRepeated (n : ℕ) (G : Graph h) {k : ℕ} (log : Option (Fin k → Record (H n) h)) : Bool :=
  log.elim false fun records => decide (∀ i, checkRound E P n G (records i) = true)

theorem checkRepeated_run_eq (n : ℕ) (x w : Message) {k : ℕ}
    (tapes : Fin k → RoundTapes P n (D.target n x).vertices) (challenges : Fin k → Bool) :
    checkRepeated E P n (D.target n x).graph (run E P D n x w tapes challenges) =
      WireSoundness.checkEncodedRun P n (D.target n x).graph (D.repeatedRun P n x w tapes challenges) := by
  rw [WireSoundness.checkEncodedRun_eq]
  cases translated : D.translate n x w with
  | none => simp [checkRepeated, run, WitnessPreservingReduction.repeatedRun, repeatedCheck, translated]
  | some order => simp [checkRepeated, run, WitnessPreservingReduction.repeatedRun, repeatedCheck,
      translated, checkRound_round]

theorem checkRepeated_accepts (correct : PerfectlyCorrect P) (n : ℕ) {x w : Message}
    (hw : R x w) {k : ℕ} (tapes : Fin k → RoundTapes P n (D.target n x).vertices)
    (challenges : Fin k → Bool) :
    checkRepeated E P n (D.target n x).graph (run E P D n x w tapes challenges) = true := by
  rw [checkRepeated_run_eq, WireSoundness.checkEncodedRun_eq]
  exact D.repeated_perfectCompleteness P correct n hw tapes challenges

/-- The bounded honest relabeling sampler, disjoint fair tapes for every
edge and party, and the verifier's fresh fair challenge. -/
noncomputable def roundCoins (n h : ℕ) : PMF (RoundTapes P n h × Bool) :=
  (PermutationDecoder.fromBits h n).bind fun π =>
    (PMF.uniformOfFintype (Edge h → Bits (P.senderCoins n))).bind fun s =>
      (PMF.uniformOfFintype (Edge h → Bits (P.receiverCoins n))).bind fun r =>
        (PMF.uniformOfFintype Bool).map fun b => (⟨π,s,r⟩,b)

noncomputable def coins (n h : ℕ) : (k : ℕ) → PMF (Fin k → RoundTapes P n h × Bool)
  | 0 => PMF.pure Fin.elim0
  | k+1 => (roundCoins P n h).bind fun head => (coins n h k).map (Fin.cons head)

/-- Sample the actual honest coins and run each fixed-tape interaction. -/
noncomputable def sampleRun (n : ℕ) (x w : Message) (k : ℕ) :
    PMF (Option (Fin k → Record (H n) (D.target n x).vertices)) :=
  (coins P n (D.target n x).vertices k).map fun tape =>
    run E P D n x w (fun i => (tape i).1) (fun i => (tape i).2)

theorem checkRepeated_sampleRun (correct : PerfectlyCorrect P) (n : ℕ) {x w : Message}
    (hw : R x w) (k : ℕ) :
    (sampleRun E P D n x w k).map (checkRepeated E P n (D.target n x).graph) = PMF.pure true := by
  rw [sampleRun, PMF.map_comp]
  have constant : checkRepeated E P n (D.target n x).graph ∘
      (fun tape : Fin k → RoundTapes P n (D.target n x).vertices × Bool =>
        run E P D n x w (fun i => (tape i).1) (fun i => (tape i).2)) = fun _ => true :=
    funext fun tape => checkRepeated_accepts E P D correct n hw _ _
  rw [constant]
  exact PMF.map_const _ _

def Complete : Prop :=
  ∀ (n : ℕ) (x w : Message), R x w →
    ∀ (tapes : Fin (logSquaredRounds n) → RoundTapes P n (D.target n x).vertices)
      (challenges : Fin (logSquaredRounds n) → Bool),
      checkRepeated E P n (D.target n x).graph (run E P D n x w tapes challenges) = true

theorem complete_iff : Complete E P D ↔ OperationalArgument.WireComplete D P := by
  simp only [Complete, OperationalArgument.WireComplete, checkRepeated_run_eq]

theorem complete (correct : PerfectlyCorrect P) : Complete E P D :=
  fun n _ _ hw tapes challenges => checkRepeated_accepts E P D correct n hw tapes challenges

theorem protocol_complete {d : ℕ → ℕ} {F : NativeTargetHash.Family} (key : ProtocolGrid.KeyWire F)
    (f : FunctionFamily d) :
    Complete (TrafficCalendar.codec key f) (PublicTheorem.protocol key f) D :=
  complete _ _ D (PublicTheorem.perfectlyCorrect key f)

end OwfCommit.CompactCompleteness
