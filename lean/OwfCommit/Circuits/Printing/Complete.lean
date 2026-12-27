import OwfCommit.Circuits.Printing.Machine

/-!
# Uniform circuit implementation of transcript simulation

The simulator plan and its circuit have exactly the same joint output for
every request and input. The comparison with a real interaction is
statistical. One negligible bound controls both failure and the error in the
recorded view.
-/
namespace OwfCommit.PrintedCircuit

open ArgumentReduction ClassicalInteraction RelationExecution
open Static (Machine bodyWriter)
open PrivateDimension (Secure Accurate Selector failure plan)
open TranscriptCircuit (Simulator Subject)
open WordAlgorithmGrowth (Poly)
open TranscriptBuffer (Processor)
open UniformDirectedCompiler (Compiler)
open Cslib.Quantum (Circuit)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2800
set_option maxHeartbeats 330000

variable {R : Relation} (D : Compiler R) {H : Processor} (S : Simulator H)
  (A : Subject) (P : BitProtocol)
local notation "D₀" => D.toBinary.toReduction

/--
For each polynomial statement-length bound, both implementations return
the same simulated state on every allowed true sample. The error bound is
chosen before the sample, including its private and reference registers.
-/
def Comparison (W : Writer) (M : Machine) : Prop :=
  ∀ c k, ∃ ε : ℕ → ℝ≥0∞, Negligible ε ∧
    ∀ n (X : TrueSample R), X.statement.length ≤ c*(n+1)^k →
      let O := plan D₀ S A n X.statement X.privateDim
      let b := request n X
      ENNReal.ofReal (failure D₀ S A n X) ≤ ε n ∧
        ∃ v, Accurate D₀ A P n X O v (ε n) ∧
          observe S.reader b (W.output b.input) X.initial =
            some ⟨O.size,O.read,v.state true⟩ ∧
          M.simulate S.reader b X.initial =
            some ⟨O.size,O.read,v.state true⟩

/--
The writer, its classical controller and the length-uniform circuit
implement one simulator. `joint` states exact implementation on arbitrary
joint inputs. `accuracy` compares its output with the real view.
-/
structure Complete (W : Writer) (C : Control W) (M : Machine) : Prop where
  emitted : Emits D S A W
  cost : Poly Request.size (C.charge S.reader)
  read : ∀ b, ∃ (q : ℕ) (G : Circuit q), C.Bounds S.reader b q G
  fixed : Static.Implements (bodyWriter W) M.family
  layout : ∀ b, M.slots b = W.capacity b
  time : ∀ U : Selector, ∃ t, Timed t M.header.output ∧
    Poly Request.size (M.charge S.reader U t)
  joint : ∀ (b : Request) {r} (ρ : JointOperator b.d r),
    M.simulate S.reader b ρ = some (observePlan (plan D₀ S A b.n b.x b.d) ρ)
  accuracy : Comparison D S A P W M

theorem complete (h : Secure D₀ S P) :
    ∃ (W : Writer) (C : Control W) (M : Machine), Complete D S A P W C M := by
  obtain ⟨W,e⟩ := emits D S A
  obtain ⟨C⟩ := control W
  obtain ⟨M,f,t⟩ := Static.build W
  have obs (b : Request) {r} (ρ : JointOperator b.d r) :
      M.simulate S.reader b ρ = observe S.reader b (W.output b.input) ρ := by
    rw [Machine.simulate,t]
    exact Static.capture_eq f e b ρ
  refine ⟨W,C,M,e,C.polynomial S.reader,fun b => C.bounds S.reader b (e.legal b),
    f,t,M.clock S.reader,fun b {_} ρ => (obs b ρ).trans (e.joint b ρ),?_⟩
  intro c k
  obtain ⟨ε,negligible,ok⟩ := accurate D S A P h e c k
  refine ⟨ε,negligible,fun n X len => ?_⟩
  obtain ⟨a,v,g,y⟩ := ok n X len
  exact ⟨a,v,g,y,(obs (request n X) X.initial).trans y⟩

/--
For every verifier, choose one writer, controller and length-uniform
machine before any individual request or initial state.
-/
def Printed : Prop :=
  ∀ V, ∃ (W : Writer) (C : Control W) (M : Machine), Complete D S V P W C M

theorem printed (h : Secure D₀ S P) : Printed D S P :=
  fun A => complete D S A P h

/--
The simulator security statement is equivalent to its formulation with
explicit polynomial-time printing, readout and length-uniform circuits.
-/
theorem secure_iff : Printed D S P ↔ Secure D₀ S P := by
  refine ⟨?_,printed D S P⟩
  intro h V c k
  obtain ⟨W,C,M,g⟩ := h V
  obtain ⟨ε,p,e⟩ := g.accuracy c k
  refine ⟨ε,p,fun n X len => ?_⟩
  obtain ⟨a,v,b,_⟩ := e n X len
  exact ⟨a,v,b⟩

end
end OwfCommit.PrintedCircuit
