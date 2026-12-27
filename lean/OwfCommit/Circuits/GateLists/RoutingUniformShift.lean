import OwfCommit.Circuits.Wiring.Commands

/-!
# Uniformly moving a gate list to a contiguous block

Every gate keeps its opcode and adjoint bit. The same displacement is
added to each operand, leaving the wires outside the block untouched.
-/
namespace OwfCommit.CircuitExchange

open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus)
open GateArithmeticTable (room lift index)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep)
open CircuitWiring (rename)

set_option backward.isDefEq.respectTransparency false

def shift (p k q : ℕ) (h : k + q ≤ p) : Fin q ↪ Fin p where
  toFun i := ⟨k+i.val, by omega⟩
  inj' := by
    intro i j e
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))

@[simp] theorem shift_val (p k q : ℕ) (h : k + q ≤ p) (i : Fin q) :
    (shift p k q h i).val = k+i.val := rfl

theorem shift_uniform {X : Type} {r p k q : X → ℕ} {u : X → Message}
    {w : ∀ x, Steps (q x)} (F : Fits r u) (P : Computes r u (digits p))
    (K : Computes r u (digits k)) (Q : Computes r u (digits q))
    (W : Commands r u (fun x => (w x).map rawStep)) (h : ∀ x, k x + q x ≤ p x) :
    Commands r u (fun x => (rename (shift (p x) (k x) (q x) (h x)) (w x)).map rawStep) :=
  CircuitWiringCommands.commands (fun x => shift (p x) (k x) (q x) (h x)) w F Q P
    (plus (room F Q) (lift F Q K) (index F Q)) W

end OwfCommit.CircuitExchange
