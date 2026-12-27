import OwfCommit.Transcripts.Simulation.Expansion
import OwfCommit.Transcripts.Simulation.Source

/-!
# The complete wire transcript in a separate register

Take the union of finite path supports over all valid graph witnesses.
The log and the simulator therefore use only public parameters, the
verifier and the initial private dimension. No choice of a true witness
is involved. A complete log must reproduce the joint result of every
online monitor, including correlations with the reference.
-/
namespace OwfCommit.TranscriptBridge
open ClassicalInteraction VerifiedSimulation HamiltonianProtocol Matrix
open RelationExecution ArgumentReduction OutputChannel CompiledViews
open scoped Classical ComplexOrder ENNReal
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

variable (A : NativePrograms) (V : A.Verifier) (P : BitProtocol) (n h : ℕ)
  (G : Graph h) (d : ℕ)

/-- The support includes the paths for every valid witness of the public graph.
Even paths whose subnormalized output vanishes can be included. -/
def publicSupport : Finset (List Event) := Finset.univ.biUnion fun C : Cycle h =>
  if ok : IsCycle C ∧ Contains G C then
    (Paths.repeated A V P n h G C d ok.1 ok.2).support
  else ∅

theorem covers (C : Cycle h) (valid : IsCycle C) (contains : Contains G C) :
    (Paths.repeated A V P n h G C d valid contains).support ⊆ publicSupport A V P n h G d := by
  intro w hw
  refine Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ _,?_⟩
  rw [dite_eq_left ⟨valid,contains⟩]
  exact hw

variable {K R} (D : WitnessPreservingReduction K R)

/-- A register chosen without the witness, auxiliary state or reference. -/
def fullLog (x : Message) (d : ℕ) : Log :=
  Log.table (publicSupport A V P n (D.target n x).vertices (D.target n x).graph
    (d * StatementRegister.width x))

variable (X : TrueSample R)

abbrev logFor := fullLog A V P n D X.statement X.privateDim

/-- Complete source view, with a separate classical output for the events
of all rounds. -/
def fullViews : ReceiverViews :=
  let B := logFor A V P n D X
  sourceViews D A V P n X B.update B.initial

/-- The real state, including a log that can be replayed after the
interaction without losing its correlations with the private output. -/
def fullReal : JointOperator (X.privateDim * (logFor A V P n D X).width) X.referenceDim :=
  let B := logFor A V P n D X
  sourceReal D A V P n X B.update B.initial

theorem full_real : (fullViews A V P n D X).state false =
    jointToOperator (fullReal A V P n D X) := source_real ..

/-- A saved event list suffices to reconstruct the exact cq state of
any finite online monitor on this run. No probability is renormalized. -/
theorem replay (m : ℕ) (δ : Update m) (a : Fin m) :
    let B := logFor A V P n D X
    sourceReal D A V P n X δ a =
      ∑ b : Fin B.width,
        attach (feed δ a (B.decode b)) (sector b b (fullReal A V P n D X)) := by
  intro B
  let Y := lifted D A V n X
  let L := Paths.repeated A V P n Y.vertices Y.graph Y.witness Y.privateDim
    Y.validCycle Y.containsCycle
  have h : output A V P n Y δ a =
      ∑ b : Fin B.width, attach (feed δ a (B.decode b))
        (sector b b (output A V P n Y B.update B.initial)) :=
    L.replay (covers A V P n Y.vertices Y.graph Y.privateDim Y.witness
      Y.validCycle Y.containsCycle) δ a Y.initial
  unfold sourceReal
  rw [h,returned_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [returned_attach]
  change _ = attach _ (sector b b (returned (d := X.privateDim)
    (w := StatementRegister.width X.statement) (output A V P n Y B.update B.initial)))
  rw [sector_returned,ite_eq_left rfl]

/-- The right hand side receives the public statement and private input,
with no witness or witness-dependent log. -/
theorem full_simulated :
    let B := fullLog A V P n D X.statement X.privateDim
    (fullViews A V P n D X).state true =
      simulate D A V P n X.statement X.privateDim X.referenceDim X.initial B.update B.initial :=
  source_simulated D A V P n X (logFor A V P n D X).update (logFor A V P n D X).initial

/-- Forgetting the complete record recovers the source verifier's joint
state, including any correlation with an entangled input. -/
theorem full_marginal :
    (withReference (discard X.privateDim (logFor A V P n D X).width) X.referenceDim).apply
        ((fullViews A V P n D X).state false) =
    ((model D (SampledHonest.programsWith A A.canonicalDilation).schedule.model).views
      P V V n X).state false := source_marginal ..

variable {P}

/-- Once the reduction and statement length bound are fixed, one negligible
error applies to every verifier, true sample and joint initial state.
This statistical estimate requires no polynomial bound on the log table. -/
theorem full_bound {B : SenderSemantics} (hide : StatisticallyHiding B.execution P)
    (C k : ℕ) : ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
      ∀ (A : NativePrograms) (V : A.Verifier) (n : ℕ) (X : TrueSample R),
        X.statement.length ≤ C * (n+1)^k → (fullViews A V P n D X).traceDistance ≤ ε n := by
  obtain ⟨ε,negl,bound⟩ := source_bound D hide C k
  exact ⟨ε,negl,fun A V n X hx =>
    bound A V n X hx _ (logFor A V P n D X).update (logFor A V P n D X).initial⟩

end
end OwfCommit.TranscriptBridge
