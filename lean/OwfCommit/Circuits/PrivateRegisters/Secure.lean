import OwfCommit.Circuits.PrivateRegisters.Accuracy

/-!
# One negligible bound for both branches of the dimension selector

The error is uniform over all reference dimensions and all entangled
inputs, without a restriction on the size of the private register.
The time bound is polynomial in the public input size including the
bit length of that register's dimension.
-/
namespace OwfCommit.PrivateDimension

open ArgumentReduction RelationExecution ClassicalInteraction OutputChannel
open TranscriptCircuit (Subject Simulator Recorder)
open TranscriptBuffer (Processor relabel)
open TranscriptBridge (Event Update feed logFor sourceViews fullViews)
open CompiledViews (withReference)
open scoped Classical ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 730000
set_option maxRecDepth 3300

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
  {H : Processor} (S : Simulator H) (P : BitProtocol)

/--
For each verifier and polynomial statement-length bound, one negligible
function bounds both the readout failure probability and the joint trace
distance on all true samples.
-/
def Secure : Prop :=
  ∀ (A : Subject) c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      ENNReal.ofReal (failure D S A n X) ≤ ε n ∧
        ∃ v, Accurate D A P n X (plan D S A n X.statement X.privateDim) v (ε n)

theorem secure (h : Simulator.Secure D S P) : Secure D S P := by
  intro A c k
  obtain ⟨ε,p,f⟩ := h A c k
  obtain ⟨η,q,g⟩ := h inactiveVerifier c k
  refine ⟨fun n => ε n + η n,p.add q,fun n X len => ?_⟩
  by_cases hd : 2^Nat.clog 2 X.privateDim = X.privateDim
  · have e := f n X len hd
    have u : ε n ≤ ε n + η n := le_self_add
    rw [failure,dite_eq_left hd,plan,dite_eq_left hd]
    exact ⟨e.failure.trans u,direct_accurate D S A P n X hd e u⟩
  · have e := g n (sample X) len one
    have u : η n ≤ ε n + η n := le_add_self
    rw [failure,dite_eq_right hd,plan,dite_eq_right hd]
    exact ⟨e.failure.trans u,silent_accurate D S A P n X hd e u⟩

namespace Accurate

variable {D P} {A : Subject} {n : ℕ} {X : TrueSample R}
  {O : Plan X.privateDim} {v : Pair ((X.privateDim*O.size)*X.referenceDim)}
  {ε : ℝ≥0∞} (h : Accurate D A P n X O v ε)

local notation "L₀" => logFor A.system A.verifier P n D X

include h

/--
Arbitrary channel postprocessing on the private and record registers
preserves the error bound, with the reference left untouched.
-/
theorem post {e : ℕ} (G : Channel (X.privateDim*O.size) e) :
    (Channel.mapViews v.views (withReference G X.referenceDim)).traceDistance ≤ ε :=
  (Channel.traceDistance_mapViews_le _ _).trans h.raw

theorem online {m : ℕ} (δ : Update m) (a : Fin m) :
    (withReference (relabel X.privateDim (feed δ a ∘ O.read)) X.referenceDim).apply
      (v.state false) = (sourceViews D A.system A.verifier P n X δ a).state false :=
  (h.statistics (feed δ a)).trans (PrivateDimension.online D A P n X δ a)

theorem full :
    (withReference (relabel X.privateDim (feed (L₀).update (L₀).initial ∘ O.read))
      X.referenceDim).apply (v.state false) =
    (fullViews A.system A.verifier P n D X).state false :=
  h.online _ _

/--
Every finite statistic of the decoded transcript inherits the same
trace-distance bound.
-/
theorem decoded {m : ℕ} (g : List Event → Fin m) :
    let y := Channel.mapViews v.views (withReference (relabel X.privateDim (g ∘ O.read))
      X.referenceDim)
    y.state true =
      (withReference (relabel X.privateDim (g ∘ O.read)) X.referenceDim).apply
        ((withReference O.channel X.referenceDim).apply (jointToOperator X.initial)) ∧
      y.traceDistance ≤ ε :=
  ⟨congrArg (withReference (relabel X.privateDim (g ∘ O.read)) X.referenceDim).apply
    h.simulated, h.post _⟩

end Accurate
end
end OwfCommit.PrivateDimension
