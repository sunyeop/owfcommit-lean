import OwfCommit.Circuits.Printing.FixedBit
import OwfCommit.Circuits.Printing.Station

/-!
# Reading the entire measurement in every round

The public input is clipped to the chosen window. The measurement record is
read separately, so all measured bits remain available even when the query
fills that window. The circuit and its private width are unchanged.
-/
namespace OwfCommit.PrintedCircuit.Static.Window

open ClassicalInteraction ProverInstruments Matrix
open FreshAncilla (Simple action complete_results results bits slice)
open CircuitFreshSender (discard binary)
open FiniteGateSet (basis)
open SharedOpening (decodeReport)
open OutputChannel (Channel)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
set_option maxRecDepth 3000

namespace Box
variable {q : ℕ → ℕ} (B : Box q) (x : B.Domain)

/--
Read the entire measured suffix when decoding the report of a quantum
move. Each outcome retains its own branch operator.
-/
def fullMove : Action Message (2^q x.n) where
  outcomes := 2^B.extra x * 2^0
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => B.row x i
    complete := by
      simp only [Finset.univ_unique,Finset.sum_singleton]
      exact B.complete x }
  report i := decodeReport (B.out x (B.label x i))

/--
Group outcomes by the first bit of the report, using false for an empty
report. The reader receives every measured bit.
-/
def fullTwo : Instrument Bool (2^q x.n) where
  rank _ := 2^B.extra x * 2^0
  kraus b i := if (B.out x (B.label x i)).headD false = b then B.row x i else 0
  complete := by
    rw [Fintype.sum_bool,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (B.complete x)
    intro i _
    cases (B.out x (B.label x i)).headD false <;> simp

theorem fullMove_eq :
    B.fullMove x = action (B.call x).body (B.call x).valid
      (fun h => decodeReport (B.out x h)) := by
  simp only [fullMove,row_eq,label_eq]
  rfl

theorem fullTwo_eq :
    B.fullTwo x = binary (B.call x).body (B.call x).valid
      (fun h => (B.out x h).headD false) := by
  simp only [fullTwo,row_eq,label_eq]
  rfl

/--
For each measured outcome, the joint branch is conjugation by the
corresponding circuit operator extended by the identity on the reference.
-/
theorem fullMove_branch (i : Fin (2^B.extra x)) {r : ℕ} (ρ : JointOperator (2^q x.n) r) :
    (B.fullMove x).instrument.branch ((B.call x).outcome i) ρ =
      let K := extendReference _ r (B.circuit.K (word x).get (B.room x) i)
      K * ρ * Kᴴ := by
  simp only [fullMove,Instrument.branch,Finset.univ_unique,Finset.sum_singleton,row_outcome]

end Box

section
open ArgumentReduction RelationExecution ProverInstruments
open CircuitModel (Strategy falseExperiment graphStrategy)
open CircuitContinuation (idle)
open SharedOpeningProgram (Program Query)
open CircuitAdaptiveGraph (paths)
open WordAlgorithmGrowth (Poly)


def Box.fullAct {q : ℕ → ℕ} (B : Box q) (n d : ℕ) (w : Message) : Action Message d :=
  if e : 2^q n = d then e ▸ B.fullMove (B.clip n w) else idle d

theorem Box.full_at_width {q : ℕ → ℕ} (B : Box q) (n : ℕ) (w : Message) :
    B.fullAct n (2^q n) w = B.fullMove (B.clip n w) := by
  rw [fullAct,dite_eq_left rfl]

namespace Station
variable {R : Relation} (A : Station R)

def full : Strategy R where
  generate n := (A.first.generate n A.only).law
  start n x G := A.later.first n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := A.later.fullAct n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := A.later.fullAct n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

theorem full_generated : A.full.generate = A.strategy.generate := rfl

theorem full_memory (n : ℕ) (z : FalseSample R) (h : z ∈ (A.full.generate n).support) :
    z.prover.dim = 2^A.first.data n :=
  A.memory n z h

end Station
end

namespace FixedBit
open NativeSenderOpening
open SenderMachine (Query)
variable (A : FixedBit)

def fullSend (n j : ℕ) (t : Transcript) (c : Message) :=
  A.later.fullMove (A.later.clip n (Query.send n j t c).encode)

def fullDecision (n : ℕ) (t : Transcript) (c : Message) :=
  A.later.fullTwo (A.later.clip n (Query.read n t c).encode)

def full (n : ℕ) : Circuit :=
  AdaptiveSender.build (A.first.state n) (A.fullSend n) (A.prepare n) (A.label n) (A.fullDecision n)

end FixedBit

end
end OwfCommit.PrintedCircuit.Static.Window
