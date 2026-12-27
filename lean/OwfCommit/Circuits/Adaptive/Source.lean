import OwfCommit.Circuits.Control.Feedforward
import OwfCommit.Circuits.Participants.GraphAgree

/-!
# Uniform adaptive generation of statements and conditional private states

The circuit measures and branches on earlier outcomes. Its observer reads the
resulting history, before measurement deferral introduces any extra work
bits. Falsity is tested on the support of this source.
-/
namespace OwfCommit.CircuitAdaptiveSource

open ArgumentReduction RelationExecution
open SharedOpeningProgram (Query)
open CircuitDefer (Program Valid port action)
open CircuitModel (Interface Frame)
open FiniteGateSet (basis)
open CircuitFeedforward (Generated)

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

def request (n : ℕ) := (Query.source n).encode

theorem fits : WordAlgorithmCalc.Fits id request := by
  refine ⟨4,1,fun n => ?_⟩
  simp [request,Query.encode,GateStream.unary]
  omega

/--
A uniform family of adaptive preparations with a classical reader for the
measurement record. The remaining data wires hold the private state.
-/
structure Source where
  data : ℕ → ℕ
  records : ℕ → ℕ
  operations : ∀ n, Program (data n) (records n)
  valid : ∀ n, Valid (operations n)
  out : ∀ n, Bits (records n) → Message
  generated : Generated id request operations out

namespace Source

variable (A : Source)

def measure (n : ℕ) :=
  action (C := Unit) (A.operations n) (A.valid n) (fun _ => none)

def statement (n : ℕ) (i : Fin (2^A.records n)) : Message :=
  A.out n ((basis _).symm i)

/--
Every measurement record of positive probability must yield a statement
with no witness for `R`. Zero-probability records impose no condition.
-/
def FalseOnly (R : Relation) : Prop :=
  ∀ n, ∀ i ∈ (SourceStopExecution.Quantum.law (A.measure n).instrument
    (SharedOpening.blankState 0)).support, ¬ HasWitness R (A.statement n i)

/--
The installed interface must implement the source port and readout and
preserve the continuation's behavior on each specified class of framed
requests.
-/
structure Installed (B I : Interface) : Prop where
  initial : ∀ n, I.source n = ⟨A.data n,port (A.operations n)⟩
  read : ∀ n (h : Bits (A.records n)),
    I.read n (request n ++ List.ofFn h ++ [false,false]) = A.out n h
  gate : ∀ n d w, Frame n w → w.take 1 = [true] → I.load n d w = B.load n d w
  later : ∀ n w, Frame n w → w.take 2 ≠ [false,false] → I.read n w = B.read n w

end Source
end
end OwfCommit.CircuitAdaptiveSource
