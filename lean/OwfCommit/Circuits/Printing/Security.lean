import OwfCommit.Circuits.Printing.Observe

/-!
# Security with the measured output of the generated circuit

The same gate list works for arbitrary joint operators. Accuracy on
physical inputs uses one negligible bound for the readout failure and
the comparison of the two joint states, for all transcript statistics.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction ClassicalInteraction RelationExecution
open TranscriptCircuit (Simulator Subject SlotsDecoder)
open PrivateDimension (Accurate Secure plan failure)
open TranscriptBuffer (Processor)
open UniformDirectedCompiler (Compiler)
open CircuitFrames (unpack)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
set_option maxRecDepth 3300

variable {R : Relation} (D : Compiler R) {H : Processor} (S : Simulator H) (A : Subject)
  (P : BitProtocol)

local notation "D₀" => D.toBinary.toReduction

structure Emits (W : Writer) : Prop where
  data : ∀ b : Request, unpack (W.output b.input) = (roomOf D S A b,output D S A b)
  legal : ∀ b : Request, Valid (unpack (W.output b.input)).2
  joint : ∀ (b : Request) {r} (ρ : JointOperator b.d r),
    observe S.reader b (W.output b.input) ρ =
      some (observePlan (plan D₀ S A b.n b.x b.d) ρ)

theorem emits : ∃ W : Writer, Emits D S A W := by
  obtain ⟨W,e⟩ := describe D S A
  refine ⟨W,e,fun b => ?_,fun b {_} ρ => ?_⟩
  · rw [e]
    exact result_valid D S A b
  · rw [observe,e]
    exact observed D S A b ρ

def request (n : ℕ) (X : TrueSample R) : Request := ⟨n,X.statement,X.privateDim⟩

def AccurateOutput (W : Writer) : Prop :=
  ∀ c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      let O := plan D₀ S A n X.statement X.privateDim
      let b := request n X
      ENNReal.ofReal (failure D₀ S A n X) ≤ ε n ∧
        ∃ v, Accurate D₀ A P n X O v (ε n) ∧
          observe S.reader b (W.output b.input) X.initial =
            some ⟨O.size,O.read,v.state true⟩

theorem accurate {W : Writer} (h : Secure D₀ S P) (e : Emits D S A W) :
    AccurateOutput D S A P W := by
  intro c k
  obtain ⟨ε,z,a⟩ := h A c k
  refine ⟨ε,z,fun n X len => ?_⟩
  obtain ⟨g,v,q⟩ := a n X len
  refine ⟨g,v,q,?_⟩
  rw [e.joint,q.simulated]
  rfl

end
end OwfCommit.PrintedCircuit
