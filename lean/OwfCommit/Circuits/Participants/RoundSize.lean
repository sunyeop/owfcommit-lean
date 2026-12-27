import OwfCommit.Arguments.Implementation.Fields
import OwfCommit.Simulation.RoundInput.Input
import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery

/-!
# Recovering the public round size from the verifier's own query

The phase tag determines which fields precede the round frame. A reply
index can be arbitrarily large, so only its binary frame is skipped.
The count of exchanges is bounded by their actual encoding length.
Neither a history scan nor a boundary for appended measurement bits is
needed once we reach the round frame.
-/
namespace OwfCommit.CircuitRoundSize

open ClassicalInteraction
open AdaptiveVerifierQuery (Phase Query)
open StackProgramCompose (Outputs)
open StackProgramUnary (ones)
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open WordAlgorithmPredicate (branch)
open WordAlgorithmEqual (words)
open WordAlgorithmScan (project)
open ArgumentImplementationFields (natural transcript)
open NPRowCodec (encodeNat encodeTranscript)
open GraphWire (frame)

open private OwfCommit.AdaptiveVerifierQuery.Query.encodePhase
  OwfCommit.AdaptiveVerifierQuery.Query.encodeHistory
  OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery

local notation "phaseBytes" => OwfCommit.AdaptiveVerifierQuery.Query.encodePhase

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

private def tag (p : Phase) : Message := (phaseBytes p).take 2

private theorem reply_fields (p : Phase) (h : tag p = [false,false]) :
    ∃ (e : ℕ) (t : Transcript) (v : Message), p = .reply e t v := by
  cases p <;> simp [tag,OwfCommit.AdaptiveVerifierQuery.Query.encodePhase] at h ⊢

private theorem delivered (p : Phase) (h : tag p = [true,false]) :
    ∃ v : Message, p = .deliver v := by
  cases p <;> simp [tag,OwfCommit.AdaptiveVerifierQuery.Query.encodePhase] at h ⊢

private theorem short (p : Phase) (w : Message)
    (a : tag p ≠ [false,false]) (b : tag p ≠ [true,false]) :
    (phaseBytes p ++ w).drop 2 = w := by
  cases p <;> first | rfl | simp [tag,OwfCommit.AdaptiveVerifierQuery.Query.encodePhase] at a b

variable {X : Type} {r : X → ℕ} {u tail : X → Message}

private theorem skip_other {p : X → Phase} (F : Fits r u)
    (T : Computes r u (fun x => tag (p x)))
    (D : Computes r u (fun x => (phaseBytes (p x) ++ tail x).drop 2))
    (other : ∀ x, tag (p x) ≠ [false,false]) : Computes r u tail := by
  apply branch F (words F T (literal F [true,false]))
  · let Y := {x : X // tag (p x) = [true,false]}
    let j : Y → X := Subtype.val
    choose v hv using fun y : Y => delivered (p (j y)) y.property
    have fields : Computes (fun y => r (j y)) (fun y => u (j y))
        (fun y => frame (v y) ++ tail (j y)) := by
      apply (D.restrict j).output
      intro y
      rw [hv]
      rfl
    exact (project (Poly.restrict F j) fields).2
  · let j := Subtype.val (p := fun x => tag (p x) ≠ [true,false])
    exact (D.restrict j).output fun y => short _ _ (other (j y)) y.property

private theorem skip_phase {p : X → Phase} (F : Fits r u)
    (Z : Computes r u (fun x => phaseBytes (p x) ++ tail x)) :
    Computes r u tail := by
  have T : Computes r u (fun x => tag (p x)) := by
    apply (WordAlgorithmSlice.take F Z (number F 2)).output
    intro x
    cases p x <;> rfl
  have D := WordAlgorithmSlice.drop F Z (number F 2)
  apply branch F (words F T (literal F [false,false]))
  · let Y := {x : X // tag (p x) = [false,false]}
    let j : Y → X := Subtype.val
    choose e t v hv using fun y : Y => reply_fields (p (j y)) y.property
    have fields : Computes (fun y => r (j y)) (fun y => u (j y))
        (fun y => encodeNat (e y) ++ (encodeTranscript (t y) ++ (frame (v y) ++ tail (j y)))) := by
      apply (D.restrict j).output
      intro y
      rw [hv]
      simp only [OwfCommit.AdaptiveVerifierQuery.Query.encodePhase,List.cons_append,List.append_assoc]
      rfl
    have R := Poly.restrict F j
    have rest := (natural R fields).2
    exact (project R (transcript R rest).2).2
  · let j := Subtype.val (p := fun x => tag (p x) ≠ [false,false])
    exact skip_other (p := fun y => p (j y)) (tail := fun y => tail (j y))
      (Poly.restrict F j) (T.restrict j) (D.restrict j) (fun y => y.property)

variable {q : X → Query}

/-- Extract exactly the framed public round. This works for all four
phases and for every suffix, including an empty one. -/
theorem query_input (F : Fits r u)
    (Z : Computes r u (fun x => (q x).encode ++ tail x)) :
    Computes r u (fun x => RoundInput.input (q x).round) := by
  let rest := fun x => OwfCommit.AdaptiveVerifierQuery.Query.encodeHistory (q x).history ++
    (OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped (q x).stopped ++ tail x)
  have fields := skip_phase (p := fun x => (q x).phase)
    (tail := fun x => frame (RoundInput.input (q x).round) ++ rest x) F
    (Z.output (fun _ => by simp only [Query.encode,rest,List.append_assoc]))
  exact (project F fields).1

/-- The binary dimension can be exponentially larger than the query.
Only its ceiling logarithm is ever materialized as a unary number. -/
theorem query_qubits (F : Fits r u)
    (Z : Computes r u (fun x => (q x).encode ++ tail x)) :
    Computes r u (digits fun x => Nat.clog 2 (q x).round.d) := by
  have fields := query_input F Z
  simp only [RoundInput.input] at fields
  exact RoundInputCodeDimension.precision F (natural F (natural F (natural F fields).2).2).1

theorem query_size (F : Fits r u)
    (Z : Computes r u (fun x => (q x).encode ++ tail x))
    (S : Poly r (fun x => (q x).round.size)) :
    Computes r u (digits fun x => (q x).round.size) :=
  (query_input F Z).seq ((RoundInputCodeInput.rank.restrict (fun x => (q x).round)).raise S)

/-- The adjacency matrix already bounds the vertex count. Thus the
only additional size condition needed to output a unary round size
is a polynomial bound for the numeric security parameter. -/
theorem query_size_iff (F : Fits r u)
    (Z : Computes r u (fun x => (q x).encode ++ tail x)) :
    Computes r u (digits fun x => (q x).round.size) ↔ Poly r (fun x => (q x).round.n) := by
  constructor
  · intro S
    exact (size F S).mono (by intro x; unfold GuessCircuitCost.Round.size SimulatorCost.size; omega)
  · intro N
    have H : Poly r (fun x => (q x).round.h) := by
      apply (fits_of_computes (query_input F Z) F).mono
      intro x
      rw [RoundInput.input_length]
      exact (Nat.le_mul_self _).trans (Nat.le_add_left ..)
    exact query_size F Z (((N.add H).add (size F (query_qubits F Z))).add (const r 1))

/-- One fixed stack program reads the query and appended bits directly.
The numerical size enters its external fuel bound only. -/
theorem query_machine : ∃ M : Machine, ∀ (q : Query) (w : Message),
    Outputs M (q.round.size + (q.encode ++ w).length) (q.encode ++ w) (ones q.round.size) := by
  let u := fun x : Query × Message => x.1.encode ++ x.2
  let r := fun x : Query × Message => x.1.round.size + (u x).length
  have F : Fits r u := (self r).mono fun _ => Nat.le_add_left ..
  have S : Poly r (fun x => x.1.round.size) := (self r).mono fun _ => Nat.le_add_right ..
  have code := query_size (q := Prod.fst) (tail := Prod.snd) F (identity _ _) S
  obtain ⟨M,ok⟩ := WordAlgorithmRelease.machine code (fits_of_computes code F)
  exact ⟨M,fun q w => ok (q,w)⟩

end OwfCommit.CircuitRoundSize
