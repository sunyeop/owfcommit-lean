import OwfCommit.Circuits.Printing.MarkerMatrix
import OwfCommit.Circuits.Ancillas.Uniform
import OwfCommit.Circuits.Wiring.Commands

/-!
# Generating the tagged measurement uniformly

The rewriter compares each original gate address to the private width.
The sole new gate is an X at the first work address. The classical
routine uses only the original index and the uniform circuit description.
-/
namespace OwfCommit.PrintedCircuit.Static.Marker

open FreshAncilla (Simple)
open CircuitDefer (Uniform)
open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus number)
open WordAlgorithmPredicate (iteWord natLt)
open WordAlgorithmRelease (literal)
open WordAlgorithmTable (Given)
open GateArithmeticTable (room lift)
open StackProgramUnary (ones)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 2300

theorem gate_count {q : ℕ} (S : Simple q) :
    (tagged S).gates.length = S.gates.length + 1 := by
  simp only [tagged,List.length_cons,CircuitWiring.length_rename]

variable {X : Type} {r q w : X → ℕ} {u : X → Message}

private theorem address (F : Fits r u) (Q : Computes r u (digits q))
    (W : Computes r u (digits w)) :
    Given r u (fun x => q x + w x)
      (fun x i => ones (route (q x) (w x) i).val) := by
  have N := plus F Q W
  have I := GateArithmeticTable.index F N
  have H := room F N
  apply (iteWord H (natLt H I (lift F N Q)) I (plus H I (number H 1))).output
  intro x
  simp only [digits,route,Function.Embedding.coeFn_mk]
  split <;> rfl

/-- A uniform family of simple calls remains uniform after adding the
one-bit prefix. The answer string of the tagged call is empty. -/
theorem uniform (S : ∀ x, Simple (q x)) (F : Fits r u) (Q : Computes r u (digits q))
    (U : Uniform r u (fun x => (S x).body)) :
    Uniform r u (fun x => (tagged (S x)).body) := by
  obtain ⟨W,G⟩ := (Simple.uniform_iff (C := S) F Q).mp U
  have W' := plus F W (number F 1)
  have R := CircuitWiringCommands.commands (fun x => route (q x) (S x).work)
    (fun x => (S x).gates) F (plus F Q W) (plus F Q W') (address F Q W) G
  have X₀ := GateStreamCodeCommands.x F (f := fun _ => false) (literal F [false]) Q
  exact Simple.uniform (C := fun x => tagged (S x)) F Q W'
    (GateStreamCodeCommands.cons F X₀ R)

end
end OwfCommit.PrintedCircuit.Static.Marker
