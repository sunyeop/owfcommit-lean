import OwfCommit.Circuits.Transcript.QuerySize

/-!
# Changing only the binary dimension in a verifier query

Use the phase layout to find the round frame. Everything after it is
copied as an opaque suffix, including the stopped flag and any appended
measurement bits. The construction never needs to know their boundary.
-/
namespace OwfCommit.TranscriptCircuit

open AdaptiveVerifierQuery (Query)
open CircuitRoundSize (query_input query_qubits)
open ArgumentImplementationFields (prefixOf natural)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmSub (minus)
open WordAlgorithmScan (wrap project)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open NPRowCodec (encodeNat)
open RoundInputCodeBinary (encoded)
open GraphWire (frame)

open private OwfCommit.AdaptiveVerifierQuery.Query.encodePhase
  OwfCommit.AdaptiveVerifierQuery.Query.encodeHistory
  OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery
open private OwfCommit.CircuitRoundSize.skip_phase from OwfCommit.Circuits.Participants.RoundSize

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

def setDimension (q : Query) (d : ℕ) : Query :=
  ⟨{ q.round with d := d },q.history,q.stopped,q.phase⟩

private def beforeRound (q : Query) := OwfCommit.AdaptiveVerifierQuery.Query.encodePhase q.phase

private def afterRound (q : Query) (t : Message) :=
  OwfCommit.AdaptiveVerifierQuery.Query.encodeHistory q.history ++
    (OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped q.stopped ++ t)

variable {X : Type} {r b : X → ℕ} {u tail : X → Message} {Q : X → Query}

private theorem split_round (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (fun x => beforeRound (Q x)) ∧
      Computes r u (fun x => RoundInput.input (Q x).round) ∧
      Computes r u (fun x => afterRound (Q x) (tail x)) := by
  let W := fun x => frame (RoundInput.input (Q x).round) ++ afterRound (Q x) (tail x)
  have all : Computes r u (fun x => beforeRound (Q x) ++ W x) := by
    apply Z.output
    intro x
    simp only [Query.encode,beforeRound,W,afterRound,List.append_assoc]
  have R : Computes r u W := OwfCommit.CircuitRoundSize.skip_phase
    (p := fun x => (Q x).phase) (tail := W) F all
  exact ⟨prefixOf F all R,project F R⟩

/-- An arbitrary new binary dimension can replace the old one, provided
its framed bits are available. No bound on its numeric value is used. -/
theorem replace_dimension {d : X → ℕ} (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode ++ tail x))
    (D : Computes r u (fun x => encodeNat (d x))) :
    Computes r u (fun x => (setDimension (Q x) (d x)).encode ++ tail x) := by
  obtain ⟨P,A,T⟩ := split_round F Z
  simp only [RoundInput.input] at A
  obtain ⟨N,R⟩ := natural F A
  obtain ⟨H,R⟩ := natural F R
  have J := (natural F R).2
  have inner := cat F (wrap F N) (cat F (wrap F H) (cat F D J))
  apply (cat F P (cat F (wrap F inner) T)).output
  intro x
  simp only [Query.encode,setDimension,RoundInput.input,beforeRound,afterRound,
    encoded,List.append_assoc]

theorem restore_qubits (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b))
    (H : ∀ x, 2^Nat.clog 2 (Q x).round.d = (Q x).round.d) :
    Computes r u (digits fun x => Nat.clog 2 (Q x).round.d) := by
  apply numEq (minus F (query_qubits F Z) B)
  intro x
  rw [enlarge_qubits _ _ (H x),Nat.add_sub_cancel]

theorem restore_dimension (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b))
    (H : ∀ x, 2^Nat.clog 2 (Q x).round.d = (Q x).round.d) :
    Computes r u (fun x => encodeNat (Q x).round.d) :=
  (ProverInitializationRow.power F (restore_qubits F Z B H)).output
    (fun x => congrArg encodeNat (H x))

theorem restore_query (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b))
    (H : ∀ x, 2^Nat.clog 2 (Q x).round.d = (Q x).round.d) :
    Computes r u (fun x => (Q x).encode ++ tail x) :=
  replace_dimension (Q := fun x => enlarge (b x) (Q x))
    (d := fun x => (Q x).round.d) F Z (restore_dimension F Z B H)

theorem enlarge_query (F : Fits r u)
    (Z : Computes r u (fun x => (Q x).encode ++ tail x))
    (B : Computes r u (digits b))
    (H : ∀ x, 2^Nat.clog 2 (Q x).round.d = (Q x).round.d) :
    Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x) := by
  have D : Computes r u (fun x => encodeNat ((Q x).round.d * 2^b x)) := by
    apply (ProverInitializationRow.power F (plus F (query_qubits F Z) B)).output
    intro x
    rw [pow_add,H x]
  exact replace_dimension F Z D

theorem enlarge_query_iff (F : Fits r u) (B : Computes r u (digits b))
    (H : ∀ x, 2^Nat.clog 2 (Q x).round.d = (Q x).round.d) :
    Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x) ↔
      Computes r u (fun x => (Q x).encode ++ tail x) :=
  ⟨fun Z => restore_query F Z B H,fun Z => enlarge_query F Z B H⟩

end OwfCommit.TranscriptCircuit
