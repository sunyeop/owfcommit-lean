import OwfCommit.Circuits.Participants.RoundSize
import OwfCommit.Arguments.Initialization.Row

/-!
# Verifier queries with an additional record register

Appending b qubits to the quantum workspace changes the dimension by
a factor of 2^b. Its binary field grows by b bits, each of which has
a length contribution in the dimension frame and in the round frame.
All other fields, including the history and stopping information, stay
unchanged.
-/
namespace OwfCommit.TranscriptCircuit

open AdaptiveVerifierQuery (Query)
open CircuitRoundSize (query_input query_qubits)
open RoundInputCodeBinary (repr encoded number_of_repr)
open RoundInputCodeDimension (precision exact_power)
open ArgumentImplementationFields (natural)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmJoin (digits size)
open WordAlgorithmScan (wrap)
open NPRowCodec (encodeNat)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

def enlarge (b : ℕ) (q : Query) : Query :=
  ⟨{ q.round with d := q.round.d * 2^b },q.history,q.stopped,q.phase⟩

theorem enlarge_qubits (b : ℕ) (q : Query) (h : 2^Nat.clog 2 q.round.d = q.round.d) :
    Nat.clog 2 (enlarge b q).round.d = Nat.clog 2 q.round.d + b := by
  have eq : (enlarge b q).round.d = 2^(Nat.clog 2 q.round.d + b) := by
    rw [pow_add,h]
    rfl
  rw [eq,Nat.clog_pow _ _ Nat.one_lt_two]

theorem enlarge_power (b : ℕ) (q : Query) (h : 2^Nat.clog 2 q.round.d = q.round.d) :
    2^Nat.clog 2 (enlarge b q).round.d = (enlarge b q).round.d := by
  rw [enlarge_qubits b q h,pow_add,h]
  rfl

theorem enlarge_size (b : ℕ) (q : Query) (h : 2^Nat.clog 2 q.round.d = q.round.d) :
    (enlarge b q).round.size = q.round.size + b := by
  unfold GuessCircuitCost.Round.size SimulatorCost.size
  rw [enlarge_qubits b q h]
  simp only [enlarge]
  omega

theorem enlarge_input_length (b : ℕ) (q : Query)
    (h : 2^Nat.clog 2 q.round.d = q.round.d) :
    (RoundInput.input (enlarge b q).round).length =
      (RoundInput.input q.round).length + 2*b := by
  have old := (exact_power _).mpr h
  have new := (exact_power _).mpr (enlarge_power b q h)
  rw [RoundInputCodeBinary.length] at old
  rw [RoundInputCodeBinary.length,enlarge_qubits b q h] at new
  rw [RoundInput.input_length,RoundInput.input_length,new,old]
  simp only [enlarge]
  omega

theorem enlarge_length (b : ℕ) (q : Query) (h : 2^Nat.clog 2 q.round.d = q.round.d) :
    (enlarge b q).encode.length = q.encode.length + 4*b := by
  simp only [Query.encode,List.length_append,GraphWire.frame_length,enlarge_input_length b q h]
  simp only [enlarge]
  omega

variable {X : Type} {r : X → ℕ} {u tail : X → Message} {Q : X → Query}

theorem query_n_repr (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (fun x => repr (Q x).round.n) := by
  have R := query_input F Z
  simp only [RoundInput.input] at R
  exact (natural F R).1

theorem query_n_binary (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (fun x => encodeNat (Q x).round.n) :=
  (wrap F (query_n_repr F Z)).output (fun _ => (encoded _).symm)

theorem query_n (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x))
    (N : Poly r (fun x => (Q x).round.n)) :
    Computes r u (digits fun x => (Q x).round.n) :=
  number_of_repr F (query_n_repr F Z) N

theorem query_n_iff (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (digits fun x => (Q x).round.n) ↔ Poly r (fun x => (Q x).round.n) :=
  ⟨size F,query_n F Z⟩

theorem query_i_repr (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (fun x => repr (Q x).round.i.val) := by
  have R := query_input F Z
  simp only [RoundInput.input] at R
  exact (natural F (natural F (natural F (natural F R).2).2).2).1

/-- The logarithmic repetition bound makes the numeric round index
polynomial even when the numeric security parameter is very large. -/
theorem query_i (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (digits fun x => (Q x).round.i.val) := by
  apply number_of_repr F (query_i_repr F Z)
  have lg := size F (precision F (query_n_repr F Z))
  apply ((lg.pow 2).add (const r 1)).mono
  intro x
  have bound := (Q x).round.i.isLt
  unfold SequentialSoundness.logSquaredRounds at bound
  omega

end OwfCommit.TranscriptCircuit
