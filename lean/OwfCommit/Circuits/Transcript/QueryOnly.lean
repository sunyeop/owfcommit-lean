import OwfCommit.Circuits.Transcript.QueryShift
import OwfCommit.Simulation.QueryCompiler.Binary

/-!
# Separating a verifier query and appended measurement bits

The adjacency matrix bounds the number of vertices, so the decoder can
skip the entire vector of edge transcripts. A stopped query has two more
frames after its tag. Only the frame lengths are used to skip those fields.
-/
namespace OwfCommit.TranscriptCircuit

open AdaptiveVerifierQuery (Query)
open CircuitRoundSize (query_input)
open ArgumentImplementationFields (prefixOf natural pastVector)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmGrowth (Poly)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmJoin (digits number)
open WordAlgorithmScan (scan past)
open WordAlgorithmArray (front first)
open WordAlgorithmBit (byBit)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)

open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
open private OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierQuery
open private OwfCommit.TranscriptCircuit.split_round from OwfCommit.Circuits.Transcript.Query

local notation "stopBits" => OwfCommit.AdaptiveVerifierQuery.Query.encodeStopped

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {X : Type} {r b : X → ℕ} {u tail : X → Message} {Q : X → Query}

theorem query_h (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (digits fun x => (Q x).round.h) := by
  have R := query_input F Z
  have h : Poly r (fun x => (Q x).round.h) := by
    apply (fits_of_computes R F).mono
    intro x
    rw [RoundInput.input_length]
    exact (Nat.le_mul_self _).trans (Nat.le_add_left ..)
  simp only [RoundInput.input] at R
  exact RoundInputCodeBinary.number_of_repr F (natural F (natural F R).2).1 h

private theorem past_stop {s : X → Option (ℕ × Message)} (F : Fits r u)
    (Z : Computes r u (fun x => stopBits (s x) ++ tail x)) :
    Computes r u tail := by
  have T := WordAlgorithmSlice.drop F Z (number F 1)
  apply (byBit F (front F Z) (scan F T (number F 2)) T).output
  intro x
  rcases s x with _|⟨j,m⟩
  · rfl
  · change WordAlgorithmScan.skip
      ((NPRowCodec.encodeNat j ++ GraphWire.frame m) ++ tail x) 2 = _
    rw [RoundInputCodeBinary.encoded,List.append_assoc,past,past]
    rfl

theorem query_tail (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u tail := by
  have suffix := (OwfCommit.TranscriptCircuit.split_round F Z).2.2
  apply past_stop (s := fun x => (Q x).stopped) F
  exact pastVector (a := fun x => OwfCommit.GraphWire.edgeVector (Q x).history)
    F (VerifierQueryBinary.count F (query_h F Z)) suffix

theorem query_only (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (fun x => (Q x).encode) :=
  prefixOf F Z (query_tail F Z)

theorem query_length (F : Fits r u) (Z : Computes r u (fun x => (Q x).encode ++ tail x)) :
    Computes r u (digits fun x => (Q x).encode.length) :=
  len F (query_only F Z)

theorem query_split_iff (F : Fits r u) :
    Computes r u (fun x => (Q x).encode ++ tail x) ↔
      Computes r u (fun x => (Q x).encode) ∧ Computes r u tail :=
  ⟨fun Z => ⟨query_only F Z,query_tail F Z⟩,fun h => cat F h.1 h.2⟩

theorem restore_query_only (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (fun x => (Q x).encode) :=
  query_only F (restore_query_general F Z B)

theorem restore_query_length (F : Fits r u)
    (Z : Computes r u (fun x => (enlarge (b x) (Q x)).encode ++ tail x))
    (B : Computes r u (digits b)) :
    Computes r u (digits fun x => (Q x).encode.length) :=
  len F (restore_query_only F Z B)

end OwfCommit.TranscriptCircuit
