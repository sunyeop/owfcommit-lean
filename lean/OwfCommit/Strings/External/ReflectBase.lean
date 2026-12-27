import OwfCommit.Strings.Arm

/-!
# The readout reflection for an externally supplied string length

The effect only depends on the sender, the public size and the
terminal transcript and control. The physical implementation has the
same extra width and instructions for every position in the same row.
-/
namespace OwfCommit.LengthReflect

open ClassicalInteraction Matrix
open StringCommitment (Sender Row Request view)
open WordAlgorithmCalc (Computes)
open WordAlgorithmJoin (digits)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open GateStream (rawStep)
open ArgumentImplementationPad (matrix)
open EdgeDephasing (selectionProjector)
open SimulatorCost (run)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {m : ℕ → ℕ} (A : Sender m) (n : ℕ) (x : Row)

def effect : Operator (2^A.width n) :=
  (run (A.read n x.1 x.2))ᴴ * selectionProjector (A.accept n x.1 x.2) *
    run (A.read n x.1 x.2)

def reflection : Operator (2^A.width n) := 1 - (2 : ℂ) • effect A n x

theorem effect_view (i : Fin (m n)) : effect A n x = (view A n x i).effect := rfl

structure Implementation {m : ℕ → ℕ} (A : Sender m) where
  extra : ℕ → Row → ℕ
  steps : ∀ n x, Steps (A.width n + extra n x)
  clean : ∀ n x, run (steps n x) * matrix (A.width n) (extra n x) =
    matrix (A.width n) (extra n x) * reflection A n x
  uniform : ∀ {X : Type} {r n : X → ℕ} {u : X → Message} (x : X → Row),
    Request r u n (fun j => (x j).1) (fun j => (x j).2) →
    Computes r u (digits fun j => extra (n j) (x j)) ∧
      Commands r u (fun j => (steps (n j) (x j)).map rawStep)

end
end OwfCommit.LengthReflect
