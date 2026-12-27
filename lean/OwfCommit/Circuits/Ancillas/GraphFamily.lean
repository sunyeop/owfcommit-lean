import OwfCommit.Circuits.Ancillas.Participant
import OwfCommit.Circuits.Ancillas.SourceNative
import OwfCommit.Circuits.Adaptive.GraphCongr

/-!
# A false-instance graph prover with fresh qubits at every move

The initial source generates a statement jointly with its surviving
private state. Later requests retain exactly that private width.
Temporary qubits and the adaptive record are both measured and passed
to the observer, in that order. Only the private state survives a move.
-/
namespace OwfCommit.CircuitFreshGraph

open CircuitModel (Strategy family)
open CircuitFreshParticipant (Family)
open CircuitFreshSource (Source)
open FreshAncilla (action)
open CircuitContinuation (idle)
open SharedOpeningProgram (Query)
open SharedOpening (decodeReport)
open ArgumentReduction RelationExecution ProverInstruments

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 2700

variable (A : Family)

def observed (n : ℕ) (w : Message) (h : Bits (A.measured n w)) :=
  A.answer n (w ++ List.ofFn h)

def measured (n : ℕ) (w : Message) :=
  action (A.operations n w) (A.ok n w) (decodeReport ∘ observed A n w)

def act (n d : ℕ) (w : Message) : Action Message d :=
  if e : 2^A.data n = d then e ▸ measured A n w else idle d

theorem at_width (n : ℕ) (w : Message) : act A n (2^A.data n) w = measured A n w := by
  rw [act,dite_eq_left rfl]

structure Prover (R : Relation) where
  source : Source
  falseOnly : source.FalseOnly R
  later : Family
  memory : ∀ n, source.data n = later.data n

namespace Prover

variable {R : Relation} (B : Prover R)

def strategy : Strategy R where
  generate n := (B.source.generate B.falseOnly n).law
  start n x G := B.later.answer n (Query.start n ⟨x,G,0,fun _ => [],[],0⟩).encode
  moves _ n x G d := {
    send j e earlier t c := act B.later n d (Query.send n ⟨x,G,j,earlier,c,d⟩ e t).encode
    answer j t b c := act B.later n d (Query.answer n ⟨x,G,j,t,c,d⟩ b).encode }

theorem dimension (n : ℕ) (z : FalseSample R) (hz : z ∈ (B.strategy.generate n).support) :
    z.prover.dim = 2^B.later.data n := by
  have h : (z.statement,z.prover) ∈ (B.source.joint n).support := by
    rw [← B.source.generate_joint B.falseOnly n,PMF.mem_support_map_iff]
    exact ⟨z,hz,rfl⟩
  obtain ⟨i,_,_,eq⟩ := (B.source.joint_support n _ _).mp h
  rw [← eq,← B.memory n]
  rfl

end Prover

def runs (R : Relation) : FalseRuns R :=
  (family (Prover.strategy (R := R))).machines.falseRuns WireSoundness.verifier

end
end OwfCommit.CircuitFreshGraph
