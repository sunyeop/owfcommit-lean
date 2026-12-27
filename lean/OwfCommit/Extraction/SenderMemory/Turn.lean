import OwfCommit.Extraction.SenderMemory.Blocks
import OwfCommit.Extraction.SenderMemory.Script

/-! Generate both possible fifth words from the same read-word
description and one clean Boolean processor. -/
namespace OwfCommit.SenderMemoryTurn
open Matrix
open StackProgramCode StackProgramUnary WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin WordAlgorithmRelease
open VerifierInputList (Commands)
open VerifierInputLoad (instructions cast_raw)
open VerifierInputWalk (Steps)
open WordAlgorithmList (concatenate)
open InstructionReaderReverse (inverse inverse_map)
open WordAlgorithmBit (byBit)
open GateStream (rawStep encodeStep)
open MeasuredProgramPlan (eval)
open MeasuredProgramLocal (action)
open SenderMemoryReflect
open SenderMemoryScript (Static Row)
open SenderMemoryBlocks (word)
open SenderMemorySign (Uniform)
open ArgumentImplementationPad (original)
open ArgumentImplementationGrow (pad_raw)
open CHVStartupWirePadding (padWord)
open EdgeDephasing (selectionProjector)
open PhysicalReadout (system)
open FiniteGateSet (basis)
open private OwfCommit.OpeningCommonLayoutPadding.castWord from OwfCommit.Opening.OpeningCommonLayoutPadding
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p t : X → ℕ} {u : X → Word}
    (W : ∀ x, Row (p x)) (input : Fits r u)

include input in
theorem static (g : ∀ x, Steps (p x+(W x).env+t x))
    (D : Static r u W) (T : Computes r u (digits t))
    (C : Commands r u (fun x => (g x).map rawStep)) (on : X → Bool)
    (H : Computes r u (fun x => [on x])) :
    Static r u (fun x => word (p x) (W x).env (t x) (optional (W x) (g x) (on x))) := by
  refine ⟨fun _ _ => rfl,plus input D.env T,?_⟩
  have A : Commands r u (fun x => (padWord (t x) (original (W x))).map rawStep) := by
    apply D.commands.output
    intro x
    dsimp only
    rw [pad_raw]
    exact congrArg (WordAlgorithmSequence.serial encodeStep)
      (cast_raw (pow_add 2 (p x) (W x).env).symm (W x).gates).symm
  have B : Commands r u (fun x => (stage (W x) (g x)).map rawStep) := by
    simp only [stage,List.map_append,SimulatorCost.backward,inverse_map]
    exact concatenate input (concatenate input A C) (inverse input A)
  have L : Commands r u (fun _ => []) := literal input _
  apply (byBit input H B L).output
  intro x
  simp only [word,SenderMemoryCast.asWord_raw,SenderMemoryReflect.optional]
  cases on x <;> rfl

local notation "ins" => ProverResponseLaw.insert

def Reflects {p : ℕ} (W : Row p) (flag : Fin (2^W.env) → Bool) (pol target : Bool)
    (V : Bool → Row p) := ∀ b k, (V b).env ≤ k → ∀ f : Fin (2^p) → Bool,
    let M := (if b = target then rotation W flag pol else 1) * ins W.blank
    eval (action k (V b) (fun _ => ())) 1 [] (fun _ => selectionProjector f) =
      Mᴴ * selectionProjector (f ∘ system) * M

include input in
theorem build (R : Computes r u (digits r)) (P : Computes r u (digits p)) (D : Static r u W)
    (flag : ∀ x, Fin (2^(W x).env) → Bool) (pol target : X → Bool)
    (H : Uniform r u (p := fun x => p x + (W x).env) (fun x => signal (flag x) (pol x)))
    (B : Computes r u (fun x => [target x])) :
    ∃ V : ∀ x, Bool → Row (p x), (∀ b, Static r u (fun x => V x b)) ∧
      ∀ x, Reflects (W x) (flag x) (pol x) (target x) (V x) := by
  obtain ⟨T,g,L,C,h⟩ := SenderMemorySign.compile input R (plus input P D.env) (fun x => signal (p := p x) (flag x) (pol x)) H
  let enabled := fun (b : Bool) x => b == target x
  refine ⟨fun x b => word (p x) (W x).env (T x) (optional (W x) (g x) (enabled b x)),?_,?_⟩
  · intro b
    apply static W input g D L C (enabled b)
    apply (byBit input B (literal input [b]) (literal input [!b])).output
    intro x
    dsimp only [enabled]
    cases target x <;> cases b <;> rfl
  · intro x b k size f
    have e := rotate (W x) (g x) (flag x) (pol x) (enabled b x) (h x)
    simp only [enabled,beq_iff_eq] at e
    simpa only [enabled] using! SenderMemoryBlocks.pull _ _ e k size f (W x).blank (D.blank x)

end
end OwfCommit.SenderMemoryTurn
