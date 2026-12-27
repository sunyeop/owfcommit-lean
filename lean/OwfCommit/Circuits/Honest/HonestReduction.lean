import OwfCommit.Circuits.Honest.HonestOrder

/-!
# Circuits for public and witness inputs of the NP argument

The directed words are obtained on all inputs. The port expansion is
computed using the graph and edge conventions of the protocol. Every
successful translation, in particular every valid witness, gives the
exact cyclic ordering of the expanded graph.
-/

namespace OwfCommit.CircuitHonest

open CircuitBoolean (Family)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmPair (pack pair)
open WordAlgorithmScan (project)
open StackProgramUnary (ones)
open PermutationIndexTable (tableOf)
open WordAlgorithmSequence (serial)
open UniformDirectedCompiler (Compiler statementInput witnessInput)
open ArgumentReduction (Relation GraphInstance)
open HamiltonianProtocol (Relabeling)
open GraphWire (frame)

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {R : Relation} (D : Compiler R)

def graphWord (G : GraphInstance) : Message :=
  pack G.vertices (ArgumentImplementationDirected.encoded G)

def orderWord {h : ℕ} (π : Relabeling h) : Message := serial ones (tableOf π)

/-- A specification of inputs for which the order translator succeeds.
The ordering and proof are not fields in the circuit's input. -/
structure Translation where
  n : ℕ
  x : Message
  w : Message
  order : Relabeling (D.toBinary.toReduction.target n x).vertices
  ok : D.toBinary.toReduction.translate n x w = some order

def Translation.input {D : Compiler R} (z : Translation D) : Message :=
  pack z.n (frame z.x ++ z.w)

structure Reduction : Prop where
  statement : ∃ A : Family, ∀ n x,
    evaluate A (statementInput n x) = D.toBinary.statement n x
  witness : ∃ A : Family, ∀ n x w,
    evaluate A (witnessInput n x w) = D.toBinary.witness n x w
  graph : ∃ A : Family, ∀ n x,
    evaluate A (pack n x) = graphWord (D.toBinary.toReduction.target n x)
  translate : Realizes (Translation.input (D := D)) (fun z => orderWord z.order)

private theorem field_length (v : Message) :
    (UniformDirectedCompiler.field v).length = 2 * v.length + 1 := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    simp only [UniformDirectedCompiler.field,List.length_cons,ih]
    omega

theorem reduction : Reduction D := by
  constructor
  · obtain ⟨A,a⟩ := realize_machine D.statements
    refine ⟨A,fun n x => (a _).trans (run_eq _ ⟨_,UniformDirectedCompiler.statement_run D n x,rfl⟩ ?_)⟩
    rw [statementInput,List.length_append,field_length,List.length_replicate]
    omega
  · obtain ⟨A,a⟩ := realize_machine D.witnesses
    refine ⟨A,fun n x w => (a _).trans
      (run_eq _ ⟨_,UniformDirectedCompiler.witness_run D n x w,rfl⟩ ?_)⟩
    rw [witnessInput,statementInput,List.length_append,List.length_append,field_length,field_length,
      List.length_replicate]
    omega
  · let u := pair (Prod.fst : ℕ × Message → ℕ) Prod.snd
    have input : Fits (fun p => (u p).length) u := self _
    obtain ⟨H,V⟩ := ArgumentImplementationDirected.target D input
      (WordAlgorithmPair.head input) (WordAlgorithmPair.tail input)
    obtain ⟨A,h⟩ := realizes_iff.mpr (WordAlgorithmPair.mk input H V)
    exact ⟨A,fun n x => h (n,x)⟩
  · let r := fun z : Translation D => z.input.length
    have input : Fits r (pair Translation.n (fun z => frame z.x ++ z.w)) := self _
    have N := WordAlgorithmPair.head input
    obtain ⟨V,W⟩ := project input (WordAlgorithmPair.tail input)
    exact realizes_iff.mpr (Order.translated D input N V W Translation.ok)

/-- The public circuit computes the same target on false statements, and
the witness circuit computes an order certifying the target on true pairs. -/
theorem Reduction.correct (h : Reduction D) :
    ∃ A B : Family, ∀ n x,
      evaluate A (pack n x) = graphWord (D.toBinary.toReduction.target n x) ∧
      (¬ ArgumentReduction.HasWitness R x →
        ¬ HamiltonianProtocol.Hamiltonian (D.toBinary.toReduction.target n x).graph) ∧
      ∀ w, R x w → ∃ π,
        D.toBinary.toReduction.translate n x w = some π ∧
        evaluate B (pack n (frame x ++ w)) = orderWord π ∧
        HamiltonianProtocol.IsCycle (HamiltonianProtocol.orderedCycle π) ∧
        HamiltonianProtocol.Contains (D.toBinary.toReduction.target n x).graph
          (HamiltonianProtocol.orderedCycle π) := by
  obtain ⟨A,a⟩ := h.graph
  obtain ⟨B,b⟩ := h.translate
  refine ⟨A,B,fun n x => ⟨a n x,D.toBinary.toReduction.false_target n,?_⟩⟩
  intro w hw
  obtain ⟨π,ok,cycle,contains⟩ := D.toBinary.toReduction.translate_valid n hw
  exact ⟨π,ok,b ⟨n,x,w,π,ok⟩,cycle,contains⟩

end OwfCommit.CircuitHonest
