import OwfCommit.Circuits.Interactions.Reach

/-!
# The input guard is inactive on covered calls

Both interfaces have the same output alphabet and process the same
measurement records. Requiring a bound on a query only at the point of
use leaves malformed replies and all later abort paths available.
-/
namespace OwfCommit.CircuitModel.NandVerifier

open ClassicalInteraction GuessCircuitCost MatrixGuess
open AdaptiveVerifierProgram (History request)
open AdaptiveVerifierQuery (Query)
open RoundScheduleTraffic (Small Table empty)
open ActiveVerifier (words)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2400

variable (A : NandVerifier)

theorem fit_load (q : Query) (fit : q.encode.length ≤ A.limit q.round.size) :
    (A.logic.denote.retime q.round.size).load q.round.n q.round.d q.encode =
    (A.denote.retime q.round.size).load q.round.n q.round.d q.encode :=
  (ite_eq_right (Nat.not_lt_of_le fit)).symm

theorem fit_reply (q : Query) (fit : q.encode.length ≤ A.limit q.round.size) :
    (A.logic.denote.retime q.round.size).reply q =
    (A.denote.retime q.round.size).reply q := by
  unfold Interface.reply
  rw [A.fit_load q fit]
  cases (A.denote.retime q.round.size).load q.round.n q.round.d q.encode <;> rfl

theorem fit_challenge (q : Query) (fit : q.encode.length ≤ A.limit q.round.size) :
    (A.logic.denote.retime q.round.size).challenge q =
    (A.denote.retime q.round.size).challenge q := by
  unfold Interface.challenge
  rw [A.fit_load q fit]
  cases (A.denote.retime q.round.size).load q.round.n q.round.d q.encode <;> rfl

theorem fit_terminal (q : Query) (fit : q.encode.length ≤ A.limit q.round.size) :
    (A.logic.denote.retime q.round.size).terminal q =
    (A.denote.retime q.round.size).terminal q := by
  unfold Interface.terminal
  rw [A.fit_load q fit]

abbrev Responses (J : Round) := ↥(words (A.alphabetSize J))
abbrev Observations (J : Round) (k : ℕ) := PublicTrace (A.Responses J) k

theorem response_length (J : Round) (x : A.Responses J) :
    x.val.length ≤ A.alphabetSize J := by
  obtain ⟨⟨l,v⟩,_,e⟩ := Finset.mem_image.mp x.property
  change List.ofFn v = x.val at e
  rw [← e,List.length_ofFn]
  exact Nat.le_of_lt_succ l.isLt

variable {A} {P : BitProtocol} {U : ℕ → ℕ} {J : Round}

theorem saved_start (A : NandVerifier) (P : BitProtocol) (U : ℕ → ℕ) (J : Round) :
    A.Saved P U J (History.start J.h) :=
  ⟨fun _ => empty,by simp [History.start]⟩

theorem partial_snoc {current : Transcript} (small : A.Partial P U J current)
    (room : current.length < P.rounds J.n) {w : Message} (size : w.length ≤ U J.n)
    (a : A.Responses J) : A.Partial P U J (current ++ [(w,a.val)]) := by
  refine ⟨by simpa using room,?_⟩
  intro pair h
  rw [List.mem_append,List.mem_singleton] at h
  rcases h with h | rfl
  · exact small.widths _ h
  · exact ⟨size,A.response_length J a⟩

end
end OwfCommit.CircuitModel.NandVerifier
