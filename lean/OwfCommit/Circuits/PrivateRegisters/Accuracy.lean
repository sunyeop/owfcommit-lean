import OwfCommit.Circuits.PrivateRegisters.Full
import OwfCommit.Circuits.PrivateRegisters.Plan

/-!
# Complete-log accuracy for arbitrary finite private registers

The comparison uses an untouched private register on the silent branch.
Moving it into and out of the reference is used only in the proof.
One pair of states works for every statistic of the transcript.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open TranscriptCircuit (Subject Simulator Recorder)
open TranscriptBuffer (Processor relabel)
open TranscriptBridge (Event logFor fullViews)
open CompiledViews (withReference)
open scoped Classical ENNReal ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option maxRecDepth 3300

/--
Normalized joint states indexed by `false` for the real view and `true`
for its simulation.
-/
structure Pair (e : ℕ) where
  state : Bool → Operator e
  positive : ∀ b, (state b).PosSemidef
  normalized : ∀ b, (state b).trace = 1

def Pair.views {e : ℕ} (v : Pair e) : ReceiverViews :=
  ⟨e,v.state,v.positive,v.normalized⟩

def pack (v : ReceiverViews) : Pair v.dim := ⟨v.state,v.positive,v.normalized⟩

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {H : Processor} (S : Simulator H) (A : Subject) (P : BitProtocol) (n : ℕ)
  (X : TrueSample R)

local notation "L₁" => logFor A.system A.verifier P n D X
local notation "v₁" => fullViews A.system A.verifier P n D X
local notation "d₀" => X.privateDim
local notation "r₀" => X.referenceDim

/--
The simulated state is the plan's exact output on the joint input. The
comparison state reproduces every finite statistic of the real event log.
Their trace distance is bounded before the statistic is selected.
-/
structure Accurate (O : Plan d₀) (v : Pair ((d₀*O.size)*r₀)) (ε : ℝ≥0∞) : Prop where
  raw : v.views.traceDistance ≤ ε
  simulated : v.state true =
    (withReference O.channel r₀).apply (jointToOperator X.initial)
  statistics : ∀ {m} (g : List Event → Fin m),
    (withReference (relabel d₀ (g ∘ O.read)) r₀).apply (v.state false) =
      (withReference (relabel d₀ (g ∘ (L₁).decode)) r₀).apply ((v₁).state false)

variable {ε η : ℝ≥0∞}

theorem direct_accurate (hd : 2^Nat.clog 2 d₀ = d₀)
    (h : Simulator.Accurate D S A P n X hd ε) (u : ε ≤ η) :
    ∃ v, Accurate D A P n X (direct D S A n X.statement d₀ hd) v η :=
  ⟨pack (Recorder.views D (S.record A) A P (S.algorithm A) n X hd),
    h.raw.trans u, h.simulated, fun {_} g => (h.statistics g).1⟩

theorem silent_accurate (bad : 2^Nat.clog 2 d₀ ≠ d₀)
    (h : Simulator.Accurate D S inactiveVerifier P n (sample X) one ε) (u : ε ≤ η) :
    ∃ v, Accurate D A P n X (silent D S n X.statement d₀) v η := by
  let v := Recorder.views D (S.record inactiveVerifier) inactiveVerifier P (S.algorithm inactiveVerifier) n (sample X) one
  let C := reindexChannel d₀ (Recorder.labels D (S.record inactiveVerifier) n X.statement 1) r₀
  refine ⟨pack (Channel.mapViews v C),
    (Channel.traceDistance_mapViews_le v C).trans (h.raw.trans u),?_,?_⟩
  · exact (congrArg C.apply h.simulated).trans
      (bypass_sample X (Simulator.channel D S inactiveVerifier n X.statement 1 one)).symm
  · intro m g
    refine (reindex_relabel (d := d₀) (r := r₀)
      (g ∘ Simulator.read D S inactiveVerifier n X.statement 1) (v.state false)).trans ?_
    exact (congrArg (reindexChannel d₀ m r₀).apply (h.statistics g).1).trans
      (statistic D A P n X bad g).symm

end
end OwfCommit.PrivateDimension
