import OwfCommit.Circuits.Printing.Live
import OwfCommit.Circuits.Printing.FixedBit

/-!
# One set of reached-state comparisons for every stopping rule

Any path that survives a public stopping rule also occurs under a
more permissive rule. It suffices to compare commands on the support
of the experiment that never stops by public decision.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open NativeSenderOpening ProverInstruments
open ClassicalInteraction (Instrument)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 3000

theorem reached_mono {A : Circuit} {P : BitProtocol} {n j : ℕ}
    {live relaxed : Transcript → Bool} {p : Position A P n}
    (h : Reached A P n live j p) (allow : ∀ t, live t = true → relaxed t = true) :
    Reached A P n relaxed j p := by
  induction h with
  | start r => exact .start r
  | @next j p q _ i weight row ih =>
    refine .next ih i weight ?_
    generalize report A P n p j i = z at row ⊢
    rcases z with _ | ⟨m,c,ρ⟩
    · exact row
    · by_cases yes : live (exchange A P n p m) = true
      · simp only [reply,yes,allow _ yes,ite_true] at row ⊢
        exact row
      · simp [reply,yes] at row

theorem reached_unstopped {A : Circuit} {P : BitProtocol} {n j : ℕ}
    {live : Transcript → Bool} {p : Position A P n} (h : Reached A P n live j p) :
    Reached A P n (fun _ => true) j p :=
  reached_mono h (fun _ _ => rfl)

section Family

variable {d : ℕ → ℕ}
  {initial initial' : ∀ n, State (d n)}
  {send send' : ∀ n, ℕ → Transcript → Message → Action Message (d n)}
  {prepare prepare' : ∀ n, Transcript → Message → OutputChannel.Channel (d n) (d n)}
  {label label' : ℕ → Transcript → Message → ℕ → Bool × Message}
  {read read' : ∀ n, Transcript → Message → Instrument Bool (d n)}

local notation "A" => (fun n => AdaptiveSender.build
  (initial n) (send n) (prepare n) (label n) (read n))
local notation "B" => (fun n => AdaptiveSender.build
  (initial' n) (send' n) (prepare' n) (label' n) (read' n))

/-- Agreement in the unstopped experiment yields the joint law and
both challenge scores for every public stopping rule. -/
theorem sameOpening_live (P : BitProtocol)
    (initEq : ∀ n, initial n = initial' n)
    (sendEq : ∀ n j, j < P.rounds n → ∀ p : Position (A n) P n,
      Reached (A n) P n (fun _ => true) j p →
      (send n j p.transcript p.control).run p.state =
        (send' n j p.transcript p.control).run p.state)
    (prepareEq : ∀ n (p : Position (A n) P n),
      Reached (A n) P n (fun _ => true) (P.rounds n) p →
      (prepare n p.transcript p.control).apply p.state.density =
        (prepare' n p.transcript p.control).apply p.state.density)
    (labelEq : ∀ n (p : Position (A n) P n),
      Reached (A n) P n (fun _ => true) (P.rounds n) p →
      ∀ i, i < d n → label n p.transcript p.control i = label' n p.transcript p.control i)
    (readEq : ∀ n (p : Position (A n) P n),
      Reached (A n) P n (fun _ => true) (P.rounds n) p →
      readEffect (read n p.transcript p.control) true =
        readEffect (read' n p.transcript p.control) true) :
    SameOpening P A B := by
  have agree (n : ℕ) (live : Transcript → Bool) :=
    live_congr P n live (send := send n) (send' := send' n)
      (prepare := prepare n) (prepare' := prepare' n) (label := label n) (label' := label' n)
      (read := read n) (read' := read' n) (initEq n)
      (fun j hj p hit => sendEq n j hj p (reached_unstopped hit))
      (fun p hit => prepareEq n p (reached_unstopped hit))
      (fun p hit => labelEq n p (reached_unstopped hit))
      (fun p hit => readEq n p (reached_unstopped hit))
  exact ⟨fun n live => (agree n live).1,fun n live => (agree n live).2⟩

end Family
end
end OwfCommit.PrintedCircuit.Static.Window
