import OwfCommit.Circuits.Printing.JourneySteps
import OwfCommit.Circuits.Printing.Widths
import OwfCommit.Circuits.Printing.FullReadout

/-!
# Per-sample prefix laws from agreement on reachable packets

Start with the correlated statement and retained quantum state. At
each call compare the complete measured action law, not just its
acceptance probability. The repetition bound is part of the premise on
prefixes, since the repetition index is serialized into each request.
-/
namespace OwfCommit.PrintedCircuit.Static.Window.Station

open ArgumentReduction RelationExecution ProverInstruments
open SharedOpeningProgram (Query)
open SequentialSoundness (logSquaredRounds)
open CircuitAdaptiveGraph (paths)
open CircuitModel (Strategy falseExperiment)
open private OwfCommit.CircuitAdaptiveGraph.fixed
  OwfCommit.CircuitAdaptiveGraph.mixture from OwfCommit.Circuits.Adaptive.GraphCongr
open private OwfCommit.NPCodecBounds.action_report from OwfCommit.Arguments.Provers.CodecBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 510000
set_option maxRecDepth 3200

variable {K : ReductionModel} {R : Relation}

namespace Journey

def Valid (u d : ℕ) (s : Message × State d) := s.1.length ≤ u

theorem prefix_eq (D : WitnessPreservingReduction K R) (P : BitProtocol) (S T : Strategy R)
    (n : ℕ) (z : FalseSample R) (u : ℕ) (k : ℕ) (bound : k ≤ logSquaredRounds n)
    (start : S.start n z.statement (D.target n z.statement) =
      T.start n z.statement (D.target n z.statement))
    (ok : (S.start n z.statement (D.target n z.statement)).length ≤ u)
    (e : Local P n u (Valid u z.prover.dim)
      (S.moves P n z.statement (D.target n z.statement) z.prover.dim).toProver
      (T.moves P n z.statement (D.target n z.statement) z.prover.dim).toProver) :
    paths D P S n z k = paths D P T n z k := by
  rw [OwfCommit.CircuitAdaptiveGraph.fixed,OwfCommit.CircuitAdaptiveGraph.fixed,← start]
  apply congrArg (PMF.map _)
  refine e.run _ _ ?_ k bound
  exact ok

theorem reports {q U : ℕ → ℕ} {B : Box q} (s : SizeBound B U) (n : ℕ) (w : Message)
    (ρ : State (2^q n)) (m : Message) (y : Message × State (2^q n))
    (hit : some (m,y) ∈ ((B.fullAct n (2^q n) w).run ρ).support) :
    m.length ≤ U n ∧ Valid (U n) (2^q n) y := by
  rw [Box.full_at_width] at hit
  obtain ⟨i,h⟩ := OwfCommit.NPCodecBounds.action_report _ _ _ _ hit
  exact s.report (B.clip n w) (B.label (B.clip n w) i) m y.1 h

end Journey

variable (A : Station R) (D : WitnessPreservingReduction K R) (P : BitProtocol)
  (T : Box A.first.data) (U L : ℕ → ℕ) (r : Responses P U)
  (s : SizeBound A.later U) (b : A.RequestBound D P U L)
  (firstEq : ∀ n (w : Message), w.length < L n → A.later.first n w = T.first n w)
  (act : ∀ n (w : Message), w.length < L n → ∀ ρ,
    (A.later.fullMove (A.later.clip n w)).run ρ = (T.move (T.clip n w)).run ρ)

local notation "S₁" => (Station.mk A.first A.only T)

include r s b firstEq act

theorem journey_paths (n : ℕ) (z : FalseSample R) (hz : z ∈ (A.full.generate n).support)
    (k : ℕ) (bound : k ≤ logSquaredRounds n) :
    paths D P A.full n z k = paths D P (S₁).strategy n z k := by
  let G := D.target n z.statement
  let w := (Query.start n ⟨z.statement,G,0,fun _ => [],[],0⟩).encode
  apply Journey.prefix_eq D P A.full (S₁).strategy n z (U n) k bound
    (firstEq n w (b.start n z hz)) (s.first n w)
  rw [A.full_memory n z hz]
  constructor
  · exact r n
  · intro j e earlier t state m y hit
    let v := (Query.send n ⟨z.statement,G,j,earlier,state.1,2^A.first.data n⟩ e t).encode
    exact Journey.reports s n v state.2 m y hit
  · intro j t flag state m y hit
    let v := (Query.answer n ⟨z.statement,G,j,t,state.1,2^A.first.data n⟩ flag).encode
    exact (Journey.reports s n v state.2 m y hit).2
  · intro j e earlier t state hj saved now live
    let v := (Query.send n ⟨z.statement,G,j,earlier,state.1,2^A.first.data n⟩ e t).encode
    change (A.later.fullAct n (2^A.first.data n) v).run state.2 =
      (T.act n (2^A.first.data n) v).run state.2
    rw [Box.full_at_width,Box.at_width]
    exact act n v (b.send n z hz j e earlier t state.1 hj saved now live) state.2
  · intro j t flag state hj saved live
    let v := (Query.answer n ⟨z.statement,G,j,t,state.1,2^A.first.data n⟩ flag).encode
    change (A.later.fullAct n (2^A.first.data n) v).run state.2 =
      (T.act n (2^A.first.data n) v).run state.2
    rw [Box.full_at_width,Box.at_width]
    exact act n v (b.answer n z hz j t flag state.1 hj saved live) state.2

theorem journey :
    (∀ n (z : FalseSample R), z ∈ (A.full.generate n).support →
      ∀ k, k ≤ logSquaredRounds n → paths D P A.full n z k = paths D P (S₁).strategy n z k) ∧
    falseExperiment D P A.full = falseExperiment D P (S₁).strategy := by
  have h := A.journey_paths D P T U L r s b firstEq act
  refine ⟨h,?_⟩
  funext n
  have g : (S₁).strategy.generate = A.full.generate := rfl
  rw [OwfCommit.CircuitAdaptiveGraph.mixture,OwfCommit.CircuitAdaptiveGraph.mixture,
    g,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport (A.full.generate n))
  funext z hz
  rw [h n z hz _ le_rfl]

end
end OwfCommit.PrintedCircuit.Static.Window.Station
