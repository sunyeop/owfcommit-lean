import OwfCommit.Circuits.Printing.Verifier
import OwfCommit.Circuits.Printing.Clock

/-!
# Verifier simulation with a retained public transcript

The real interaction uses the verifier's basis-input circuit. The simulator
uses one circuit per public input length, a classical header and a shared log
decoder. Both views include the private output and reference alongside a
finite statistic of the complete event log.
-/
namespace OwfCommit.PrintedCircuit.Static

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open PrivateDimension (Pair Selector)
open TranscriptCircuit (Subject Simulator SlotsDecoder)
open TranscriptBuffer (Processor relabel)
open TranscriptBridge (Event logFor fullViews)
open UniformDirectedCompiler (Compiler)
open CompiledViews (withReference)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 3100

variable {R : Relation} (D : Compiler R) {H : Processor} (L : SlotsDecoder H)
  (V : Verifier) (P : BitProtocol) (M : Machine)

local notation "D₀" => D.toBinary.toReduction

/--
Read a statistic of the real transcript while retaining the verifier's
private register and the reference system.
-/
def actual (n : ℕ) (X : TrueSample R) {m : ℕ} (g : List Event → Fin m) :=
  let A := CircuitContinuation.programs
  let f := (logFor A V.port P n D₀ X).decode
  let v := fullViews A V.port P n D₀ X
  (withReference (relabel X.privateDim (g ∘ f)) X.referenceDim).apply (v.state false)

open TranscriptBridge (real programs Update attach sourceReal fullReal lifted returned)

theorem watched (n h : ℕ) (G : HamiltonianProtocol.Graph h) (C : HamiltonianProtocol.Cycle h)
    (d : ℕ) {m : ℕ} (δ : Update m) :
    real (programs CircuitContinuation.programs)
      (TranscriptBridge.observed CircuitContinuation.programs V.port d δ) P n h G C (d*m) =
    real (programs FreshAncilla.programs)
      (TranscriptBridge.observed FreshAncilla.programs V.adaptive d δ) P n h G C (d*m) := by
  rw [Verifier.port_eq]
  unfold real
  congr 1

theorem monitored (n : ℕ) (X : TrueSample R) {k : ℕ} (δ : Update k) (a : Fin k) :
    sourceReal D₀ CircuitContinuation.programs V.port P n X δ a =
      sourceReal D₀ FreshAncilla.programs V.adaptive P n X δ a := by
  unfold sourceReal TranscriptBridge.output
  rw [watched]
  rfl

theorem actual_eq (n : ℕ) (X : TrueSample R) {m : ℕ} (g : List Event → Fin m) :
    actual D V P n X g =
      let A := FreshAncilla.programs
      let f := (logFor A V.adaptive P n D₀ X).decode
      let v := fullViews A V.adaptive P n D₀ X
      (withReference (relabel X.privateDim (g ∘ f)) X.referenceDim).apply (v.state false) := by
  dsimp only [actual]
  rw [TranscriptBridge.full_real]
  let A := CircuitContinuation.programs
  let B := FreshAncilla.programs
  let T := logFor A V.port P n D₀ X
  refine TranscriptCircuit.Replay.labels D₀ B V.adaptive P n X _ T.decode
    (fullReal A V.port P n D₀ X) ?_ g
  intro k δ a
  rw [← monitored D V P]
  exact TranscriptBridge.replay A V.port P n D₀ X k δ a

def statistic {d r : ℕ} (z : Observation d r) {m : ℕ} (g : List Event → Fin m) :=
  (withReference (relabel d (g ∘ z.read)) r).apply z.state

/--
For each polynomial bound on statement length, one negligible error bound
covers all true samples. For a given sample the simulated joint output is
fixed before any finite statistic of the log is chosen.
-/
def Close : Prop :=
  ∀ c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      ∃ z : Observation X.privateDim X.referenceDim,
        M.simulate L (request n X) X.initial = some z ∧
        ∀ {m} (g : List Event → Fin m),
          ∃ v : Pair ((X.privateDim*m)*X.referenceDim),
            v.state false = actual D V P n X g ∧
            v.state true = statistic z g ∧ v.views.traceDistance ≤ ε n

theorem close {S : Simulator H} {W : Writer} {C : Control W}
    (h : Complete D S (.fresh V.adaptive) P W C M) : Close D S.reader V P M := by
  intro c k
  obtain ⟨ε,p,b⟩ := h.accuracy c k
  refine ⟨ε,p,fun n X len => ?_⟩
  obtain ⟨_,v,t,_,e⟩ := b n X len
  let O := PrivateDimension.plan D₀ S (.fresh V.adaptive) n X.statement X.privateDim
  refine ⟨⟨O.size,O.read,v.state true⟩,e,fun {m} g => ?_⟩
  let C₀ := withReference (relabel X.privateDim (g ∘ O.read)) X.referenceDim
  refine ⟨PrivateDimension.pack (Channel.mapViews v.views C₀),?_,rfl,
    (Channel.traceDistance_mapViews_le v.views C₀).trans t.raw⟩
  rw [actual_eq]
  exact t.statistics g

/--
Choose one simulator for the verifier. The private-dimension selector can
change the cost analysis while leaving the simulator and decoder fixed.
-/
theorem Verifier.simulated {S : Simulator H} (h : Printed D S P) :
    ∃ (M : Machine), Close D S.reader V P M ∧
      ∀ U : Selector, ∃ (G : Panel M.family) (t : ℕ → ℕ), M.Timetable S.reader U G t := by
  obtain ⟨W,C,M,q⟩ := h (.fresh V.adaptive)
  exact ⟨M,close D V P M q,M.timetable S.reader⟩

end
end OwfCommit.PrintedCircuit.Static
