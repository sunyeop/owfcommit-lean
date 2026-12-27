import OwfCommit.Circuits.Ancillas.Family
import OwfCommit.Circuits.Ancillas.Action
import OwfCommit.Circuits.Adaptive.Source
import OwfCommit.Circuits.Uniform.Standard

/-!
# Adaptive false-statement sources with a temporary quantum register

Only the private prefix survives initialization. The classical statement
can depend on the full terminal work measurement and on the history of
adaptive measurements and NAND instructions. Falsity is tested on the
original measurement before any compilation or installation.
-/
namespace OwfCommit.CircuitFreshSource

open ArgumentReduction RelationExecution
open CircuitAdaptiveSource (request)
open CircuitDefer (Program Valid)
open FreshAncilla (Generated action results bits port)
open CircuitModel (Interface Frame)
open CircuitStandard (Width)
open SharedOpening (blankState)

noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

structure Source where
  data : ℕ → ℕ
  data_width : Width data
  work : ℕ → ℕ
  records : ℕ → ℕ
  operations : ∀ n, Program (data n + work n) (records n)
  valid : ∀ n, Valid (operations n)
  out : ∀ n, Bits (work n + records n) → Message
  generated : Generated id request operations out

namespace Source

variable (A : Source)

abbrev Outcome (n : ℕ) := Fin (2^A.work n * 2^A.records n)

def measure (n : ℕ) :=
  action (A.operations n) (A.valid n) (fun _ => none)

def readout (n : ℕ) (i : A.Outcome n) : Bits (A.work n + A.records n) :=
  bits (results (A.work n) (A.records n) i).1 (results (A.work n) (A.records n) i).2

def statement (n : ℕ) (i : A.Outcome n) : Message := A.out n (A.readout n i)

def law (n : ℕ) : PMF (A.Outcome n) :=
  SourceStopExecution.Quantum.law (A.measure n).instrument (blankState 0)

def FalseOnly (R : Relation) : Prop :=
  ∀ n, ∀ i ∈ (A.law n).support, ¬ HasWitness R (A.statement n i)

/-- Installation preserves the full observer input up to the two
clean scratch bits and implements the original graph continuation. -/
structure Installed (B I : Interface) : Prop where
  initial : ∀ n, I.source n = ⟨A.data n,port (A.operations n)⟩
  read : ∀ n (h : Bits (A.work n + A.records n)),
    I.read n (request n ++ List.ofFn h ++ [false,false]) = A.out n h
  gate : ∀ n d w, Frame n w → w.take 1 = [true] → I.load n d w = B.load n d w
  later : ∀ n w, Frame n w → w.take 2 ≠ [false,false] → I.read n w = B.read n w

end Source
end
end OwfCommit.CircuitFreshSource
