import OwfCommit.Arguments.Implementation.Directed
import OwfCommit.Circuits.Printing.Public

/-!
# Generating the graph input of the simulator from a source statement

The public round input uses a square table. Its row and column come from
division and remainder of a single index. Only entries strictly above the
diagonal contain the adjacency test of the expanded directed graph.
-/
namespace OwfCommit.PrintedCircuit

open ClassicalInteraction DirectedHamiltonian
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmMul (times)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (bits)
open GateArithmeticTable (room lift index)
open ArgumentImplementationGraph (arcs parsed statement)
open RoundInput (adjacency)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

private theorem expandedTable {X : Type} {r k : X → ℕ} {u v : X → Message}
    (F : Fits r u) (K : Computes r u (digits k)) (V : Computes r u v) :
    Computes r u (fun x => adjacency (expand (arcs (k x) (v x)))) := by
  let h := fun x => Expanded (k x)
  let m := fun x => h x * h x
  have H : Computes r u (digits h) := times F (plus F K (number F 1)) (number F 3)
  have M : Computes r u (digits m) := times F H H
  apply bits F M
  let a := fun i : Range m => (finProdFinEquiv.symm i.2 : Fin (h i.1) × Fin (h i.1)).1
  let b := fun i : Range m => (finProdFinEquiv.symm i.2 : Fin (h i.1) × Fin (h i.1)).2
  have T := room F M
  have J := index F M
  have D := lift F M H
  have A := WordAlgorithmSum.floor T J D
  have B := WordAlgorithmSum.modulo T J D
  have W := (WordAlgorithmPair.tail T).seq (V.restrict (fun i : Range m => i.1))
  have G := ArgumentImplementationExpand.adjacent a b T (lift F M K) W A B
  apply (WordAlgorithmPredicate.and T (WordAlgorithmPredicate.natLt T A B) G).output
  intro i
  change [decide (a i < b i ∧ Adj (arcs (k i.1) (v i.1)) (a i) (b i))] =
    [if good : a i < b i then expand (arcs (k i.1) (v i.1)) ⟨(a i,b i),good⟩ else false]
  by_cases good : a i < b i <;> simp [good,expand]

private theorem decodedTable {X : Type} {r : X → ℕ} {u v : X → Message}
    (F : Fits r u) (V : Computes r u v) :
    Computes r u (fun x => adjacency (ArgumentImplementationDirected.convert (decodeGraph (v x))).graph) := by
  obtain ⟨K,W⟩ := ArgumentImplementationGraph.extract F V
  apply (expandedTable F K W).output
  intro x
  rw [parsed]
  rfl

theorem graphTable {X : Type} {R : ArgumentReduction.Relation} {r n : X → ℕ}
    {u v : X → Message} (C : UniformDirectedCompiler.Compiler R) (F : Fits r u)
    (N : Computes r u (digits n)) (V : Computes r u v) :
    Computes r u (digits fun x => (C.toBinary.toReduction.target (n x) (v x)).vertices) ∧
    Computes r u (fun x => adjacency (C.toBinary.toReduction.target (n x) (v x)).graph) :=
  ⟨(ArgumentImplementationDirected.target C F N V).1, decodedTable F (statement C F N V)⟩

end OwfCommit.PrintedCircuit
