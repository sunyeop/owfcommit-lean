import OwfCommit.Circuits.Printing.Decode
import OwfCommit.Circuits.Printing.Dispatch
import OwfCommit.Circuits.Ancillas.Participant

/-!
# Allocating the old input tape for a fixed circuit

A single bound on the prefix is enough for all work suffixes at one
security parameter. It covers both the numerical address with a marker
and the raw history used in a graph interaction.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open AdaptiveSender (Input input limit)
open CircuitModel (machine Interface)
open SharedOpeningProgram (Hardware)
open FreshAncilla (Simple generated_iff)
open CircuitStandard (Width width_iff)
open CircuitInverter (sized_iff)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open FiniteGateSet (basis)
open CircuitDefer (blank)

open AdaptiveSender (fits limit_computes)
open WordAlgorithmPair (head tail)
open WordAlgorithmGrowth (Poly self)
open CircuitFeedforward (encode_iff poly_iff)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 2800

namespace Box

variable (A : Origin) (B : Box A.data) (f : Mode)

def needed (n : ℕ) := B.window n + f.bytes (B.slots n)

theorem needed_poly : Poly id (needed A B f) := by
  have F := WordAlgorithmJoin.fit.mpr (self (id : ℕ → ℕ))
  have L := limit_computes B.coefficient B.degree
  have K := f.bytes_computes F B.slots_code
  exact WordAlgorithmJoin.size F (WordAlgorithmJoin.plus F L K)

theorem reserve : ∃ c k, ∀ n, needed A B f n ≤ limit c k n := by
  obtain ⟨c,k,H⟩ := needed_poly A B f
  exact ⟨c,k,fun n => (H n).trans (Nat.le_add_right _ 2)⟩

def cap := (reserve A B f).choose

def exponent := (reserve A B f).choose_spec.choose

theorem room_take (n : ℕ) :
    B.window n + f.bytes (B.slots n) ≤ limit (cap A B f) (exponent A B f) n :=
  (reserve A B f).choose_spec.choose_spec n

def install : CircuitFreshParticipant.Family where
  coefficient := cap A B f
  degree := exponent A B f
  data := A.data
  data_width := A.data_width
  work n w := (dispatch A B f n w).work
  records _ _ := 0
  program n w := (dispatch A B f n w).body
  valid n w := (dispatch A B f n w).valid
  out := B.read f
  writer := (encode_iff (fits _ _)).mpr (uniform_dispatch A B f _ _)
  reader := by
    have F := fits (cap A B f) (exponent A B f)
    exact (poly_iff F).mpr (B.read_computes f F
      (head (a := Input.n) (v := Input.w) F) (tail (a := Input.n) (v := Input.w) F))

theorem install_first (n : ℕ) (w : Message) (h : f.test w = true) :
    (install A B f).answer n w = B.first n w :=
  B.read_first f n w ((Nat.le_add_right ..).trans (room_take A B f n)) h

theorem install_answer (n : ℕ) (w : Message) (h : f.test w = false) (g : 2 ≤ w.length)
    (b : Bits (B.extra (B.clip n w))) :
    (install A B f).answer n (w ++ f.code b) = B.answer (B.clip n w) b :=
  B.read_code f n w (room_take A B f n) h g b

def loaded (n : ℕ) (w : Message) : Simple (A.data n) :=
  dispatch A B f n ((install A B f).atInput n w).w

theorem loaded_eq (n : ℕ) (w : Message) :
    loaded A B f n w = dispatch A B f n w :=
  dispatch_take A B f n w ((Nat.le_add_right ..).trans (room_take A B f n))

theorem load_next (n : ℕ) (w : Message) (h : w.take 2 ≠ [false,false]) :
    loaded A B f n w = wrapped f (B.call (B.clip n w)) := by
  rw [loaded_eq,dispatch,ite_eq_right h]

theorem load_source (n : ℕ) :
    loaded A B f n (SenderMachine.Query.source n).encode = A.call n := by
  rw [loaded_eq,dispatch,ite_eq_left (by rfl)]

end Box
end
end OwfCommit.PrintedCircuit.Static.Window
