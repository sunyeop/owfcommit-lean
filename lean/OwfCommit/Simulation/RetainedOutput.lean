import OwfCommit.Protocol.NPArguments
import OwfCommit.Simulation.RetainedFields

/-!
# Post-processing the retained verifier state

Apply the same channel to the verifier's private register in the real and
simulated views, leaving the reference untouched. Trace distance cannot
increase. A field measurement can report messages encoded in that register.
Messages erased during the interaction require a separate recording
argument. The statistical estimate places no cost bound on an arbitrary
readout channel.
-/
namespace OwfCommit.RetainedView

open ArgumentReduction RelationExecution OutputChannel
open TargetReductionEndpoint (publicIndex code costs)
open LengthNormalization (Secure normalized)
open ProtocolConstructionEndpoint (protocol)
open UniformDirectedCompiler (Compiler)
open ArgumentImplementationAvailable SharedOpeningProgram
open HonestImplementationTiming (Efficient)
open scoped ENNReal

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 2400
set_option maxHeartbeats 650000

/-- A label is already classical if entries between different label
values vanish, even with the reference register present. -/
def ClassicalField {d r m : ℕ} (label : Fin d → Fin m) (ρ : Operator (d*r)) : Prop :=
  ∀ i j, label i ≠ label j → ∀ u v : Fin r,
    ρ (finProdFinEquiv (i,u)) (finProdFinEquiv (j,v)) = 0

/-- Appending a copy of an already classical field in both branches
preserves the joint trace distance exactly. -/
theorem classical_distance {R : Relation} (W : RelationViewModel) (P : BitProtocol)
    (A : W.Verifier) (S : W.Simulator) (n : ℕ) (X : TrueSample R)
    {m : ℕ} (label : Fin X.privateDim → Fin m)
    (saved : ∀ b, ClassicalField (r := X.referenceDim) label ((W.views P A S n X).state b)) :
    (Channel.mapViews (W.views P A S n X)
      (CompiledViews.withReference (record label) X.referenceDim)).traceDistance =
      (W.views P A S n X).traceDistance := by
  let v := W.views P A S n X
  let w := Channel.mapViews v (CompiledViews.withReference (record label) X.referenceDim)
  have recover : TestsThrough v w := by
    apply Channel.testsThrough (CompiledViews.withReference (discard X.privateDim m) X.referenceDim)
    intro b
    exact (discard_record label (v.state b) (saved b)).symm
  exact le_antisymm (Channel.traceDistance_mapViews_le _ _) recover.distance_le

/-- The bound is fixed before the statement, witness, initial state and
readout. Labels may encode a full collection of stored messages. -/
def Readouts {R : Relation} (W : RelationViewModel) (P : BitProtocol)
    (choose : W.Verifier → W.Simulator) : Prop :=
  ∀ A C k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ C * (n+1)^k →
      let v := W.views P A (choose A) n X
      v.traceDistance ≤ ε n ∧
      (∀ e (D : Channel X.privateDim e),
        (Channel.mapViews v (CompiledViews.withReference D X.referenceDim)).traceDistance ≤ ε n) ∧
      (∀ m (label : Fin X.privateDim → Fin m),
        (Channel.mapViews v (CompiledViews.withReference (record label)
          X.referenceDim)).traceDistance ≤ ε n)

/-- By contractivity, the simulator's error bound works simultaneously for
every output channel on retained memory, including every basis readout. -/
theorem readouts_of_secure_simulator {R : Relation} {W : RelationViewModel} {P : BitProtocol}
    {choose : W.Verifier → W.Simulator} (h : SourceSimulator.SecureWith (R := R) W P choose) :
    Readouts (R := R) W P choose := by
  intro A C k
  obtain ⟨ε,negl,bound⟩ := h A C k
  refine ⟨ε,negl,?_⟩
  intro n X hx v
  have base : v.traceDistance ≤ ε n := bound n X hx
  have all (e : ℕ) (D : Channel X.privateDim e) :=
    (Channel.traceDistance_mapViews_le v (CompiledViews.withReference D X.referenceDim)).trans base
  exact ⟨base,all,fun m label => all _ (record label)⟩

variable {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f)

local notation "I₀" => publicIndex hf
local notation "g₀" => (normalized hf).g
local notation "P₀" => PublicTheorem.protocol (I₀).wire g₀
local notation "N₀" => InputSizedVerifier.compactPrograms I₀ g₀
local notation "G₀" => RejectedRoundLink.generated I₀ g₀
  (CoherentSimulationCore.source (normalized hf).secure (code hf) (normalized hf).code)
local notation "S₀" => MeasuredBranchSimulator.rounds P₀ G₀

/-- Keep the exact compiler, real protocol, simulator and time bounds
of the NP argument. The same compiler witnesses all readouts. -/
def Argument (R : Relation) : Prop :=
  ∃ D : Compiler R,
    TrafficArgument.Conclusion (I := I₀) (f := g₀) D.toBinary.toReduction
      SenderMachine.interpreter
      (NPGenerator.install (uniformFamily R) uniformGenerators) Efficient
      (HonestArgumentCost.clocks D.toBinary.toReduction (costs hf)) N₀ S₀
      (SourceSimulator.registerClock D.toBinary.toReduction (G₀).clock).time ∧
    Readouts (R := R) (TrafficArgument.views I₀ g₀ D.toBinary.toReduction N₀ S₀)
      (protocol hf) id

/-- Use the compiler and simulator witnessing the NP argument for all
readouts, with the same bounds on their running times. -/
theorem extend {R : Relation} (h : NPArguments.Argument hf R) : Argument hf R := by
  obtain ⟨D,H⟩ := h
  exact ⟨D,H,readouts_of_secure_simulator H.compiledViews⟩

end
end OwfCommit.RetainedView
