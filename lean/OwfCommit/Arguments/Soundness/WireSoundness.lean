import OwfCommit.Arguments.Graph.GraphWire
import OwfCommit.Arguments.Graph.GraphInteraction

/-!
# Verification of encoded graph responses

Checking the encoded responses reproduces the graph verifier's decision for every recorded
round. With perfect commitment correctness, an honest full opening on challenge zero and an
empty reply on challenge one succeed with probability one half under a fair challenge.
-/
namespace OwfCommit.WireSoundness

open GraphInteraction HamiltonianProtocol ArgumentReduction
open RelationExecution SequentialSoundness Filter
open scoped ENNReal
noncomputable section

def verifier : WireChecker := fun P n G => GraphWire.checkWire P n G.graph

def encodeAnswer {h : ℕ} (a : Option (Response h)) : Message := a.elim [] GraphWire.encode

theorem check_encodeAnswer {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h)
    (t : Commitments h) (b : Bool) (a : Option (Response h)) :
    GraphWire.checkWire P n G t b (encodeAnswer a) = check P n G t b a := by
  cases a with
  | none => rfl
  | some a => simp [GraphWire.checkWire,encodeAnswer]

def checkEncodedRun {h k : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h)
    (records : Option (Fin k → RoundRecord h)) : Bool :=
  records.elim false fun log => decide (∀ i, let r := log i
    GraphWire.checkWire P n G r.commitments r.challenge (encodeAnswer r.response) = true)

theorem checkEncodedRun_eq {h k : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h)
    (records : Option (Fin k → RoundRecord h)) :
    checkEncodedRun P n G records = repeatedCheck P n G records := by
  apply Bool.eq_iff_iff.mpr
  cases records with
  | none => rfl
  | some log =>
    change (decide (∀ i, GraphWire.checkWire P n G (log i).commitments (log i).challenge
      (encodeAnswer (log i).response) = true) = true) ↔
        decide (∀ i, (log i).accepts P n G = true) = true
    rw [decide_eq_true_eq,decide_eq_true_eq]
    simp only [check_encodeAnswer,RoundRecord.accepts]

/-- The half-success fallback commits to a relabeling and sends a full
    honest opening on challenge zero. Its response on challenge one is
    the empty malformed word. This works for every graph and all tapes. -/
theorem fallback {h : ℕ} (P : BitProtocol) (correct : PerfectlyCorrect P) (n : ℕ) (G : Graph h)
    (π : Relabeling h) (s : Edge h → Bits (P.senderCoins n)) (r : Edge h → Bits (P.receiverCoins n))
    (b : Bool) : GraphWire.checkWire P n G (honestCommit P n G π s r) b
      (if b then [] else GraphWire.encode (.full (honestFullResponse P n G π s r))) = !b := by
  cases b with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, GraphWire.checkWire, GraphWire.decode_encode]
    apply decide_eq_true
    intro e
    exact correct n _ _ _

end
end OwfCommit.WireSoundness
