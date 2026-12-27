import OwfCommit.Circuits.Transcript.QueryOnly
import OwfCommit.Circuits.Transcript.Recover
import OwfCommit.Circuits.Transcript.Mask

/-!
# Recovering the original verifier's clock inside a wider register

For a fixed controller, one polynomial in the original input size
bounds both a terminal request and its wire record. The original size
is not a public side input. It is recovered by a bounded search from
the encoded dimension of the enlarged verifier, even for the reader
which receives a measurement history after the request.
-/
namespace OwfCommit.TranscriptCircuit

open GuessCircuitCost (Round)
open AdaptiveVerifierQuery (Query)
open WordAlgorithmCalc (Fits Computes identity)
open WordAlgorithmGrowth (Poly const self)
open WordAlgorithmJoin (digits)
open CircuitRoundSize (query_size query_qubits)
open TranscriptBridge.Terminal (Writer)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

structure Request (c k : ℕ) where
  q : Query
  dimension : 2^Nat.clog 2 q.round.d = q.round.d
  bounded : q.encode.length ≤ capacity c k q.round.size

namespace Request

variable {c k : ℕ}

def bits (x : Request c k) := bankWidth c k x.q.round.n x.q.round.size
def room (x : Request c k) := capacity c k x.q.round.size
def extended (x : Request c k) := enlarge x.bits x.q
def bytes (x : Request c k) := x.extended.encode
def size (x : Request c k) := x.extended.round.size

theorem size_eq (x : Request c k) :
    x.size = largeSize c k x.q.round.n x.q.round.size := by
  unfold size extended Round.size SimulatorCost.size
  rw [enlarge_qubits _ _ x.dimension]
  change x.q.round.n + x.q.round.h + (Nat.clog 2 x.q.round.d + x.bits) + 1 =
    (x.q.round.n + x.q.round.h + Nat.clog 2 x.q.round.d + 1) + x.bits
  omega

theorem length_eq (x : Request c k) :
    x.bytes.length = x.q.encode.length + 4*x.bits :=
  enlarge_length _ _ x.dimension

theorem original_le (x : Request c k) : x.q.round.size ≤ x.size := by
  rw [size_eq]
  exact Nat.le_add_right ..

theorem wires_le (x : Request c k) : x.bits ≤ x.size := by
  rw [size_eq]
  exact Nat.le_add_left ..

theorem n_le (x : Request c k) : x.q.round.n ≤ x.size :=
  (show x.q.round.n ≤ x.q.round.size by unfold Round.size SimulatorCost.size; omega).trans x.original_le

theorem room_le (x : Request c k) : x.room ≤ x.bits := by
  have e : 0 < (x.q.round.n+1)^2 := by positivity
  exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ e)

theorem fits (c k : ℕ) : Fits (size (c := c) (k := k)) bytes := by
  apply ((const size 5).mul (self size)).mono
  intro x
  rw [length_eq]
  have a : x.q.encode.length ≤ x.room := x.bounded
  have := x.room_le
  have := x.wires_le
  omega

section Inputs
variable {X : Type} {r : X → ℕ} {u tail : X → Message} (j : X → Request c k)
  (F : Fits r u) (Z : Computes r u (fun y => (j y).bytes ++ tail y))
  (sz : Poly r (fun y => (j y).size))

include F Z sz

theorem lengths :
    Computes r u (digits fun y => (j y).q.round.n) ∧
    Computes r u (digits fun y => (j y).q.round.size) ∧
    Computes r u (digits fun y => (j y).bits) := by
  have N : Computes r u (digits fun y => (j y).q.round.n) :=
    query_n (Q := fun y => (j y).extended) F Z (sz.mono (fun y => (j y).n_le))
  have pos : Computes r u (digits fun y => largeSize c k (j y).q.round.n (j y).q.round.size) :=
    WordAlgorithmSum.numEq (query_size (q := fun y => (j y).extended) F Z sz)
      (fun y => (j y).size_eq)
  have S := recover_size c k (s := fun y => (j y).q.round.size) F N pos
  exact ⟨N,S,bankWidth_computes c k F N S⟩

theorem original :
    Computes r u (fun y => (j y).q.encode ++ tail y) :=
  restore_query (Q := fun y => (j y).q) (b := fun y => (j y).bits)
    F Z (lengths j F Z sz).2.2 (fun y => (j y).dimension)

end Inputs

theorem basic (c k : ℕ) :
    Computes (size (c := c) (k := k)) bytes (fun x => x.bytes ++ []) :=
  (identity _ _).output (fun _ => (List.append_nil _).symm)

theorem restored (c k : ℕ) :
    Computes (size (c := c) (k := k)) bytes (fun x => x.q.encode ++ []) :=
  original id (fits c k) (basic c k) (self _)

theorem widths (c k : ℕ) :
    Computes (size (c := c) (k := k)) bytes (digits bits) :=
  (lengths id (fits c k) (basic c k) (self _)).2.2

theorem masks (W : Writer) (c k : ℕ) :
    Computes (size (c := c) (k := k)) bytes
      (fun x => List.ofFn (terminalMask W x.room x.q)) := by
  have F := fits c k
  have h := restored c k
  obtain ⟨N,S,_⟩ := lengths id F (basic c k) (self _)
  exact terminal_mask_computes W (Q := q) (B := room) F N (query_i F h)
    (query_only F h) (capacity_computes c k F S)

end Request
end OwfCommit.TranscriptCircuit
