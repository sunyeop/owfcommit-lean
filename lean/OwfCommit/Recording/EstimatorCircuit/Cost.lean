import OwfCommit.Recording.EstimatorCircuit.Plan

/-! Both the device workspace and the per-instruction time budget are polynomial
in the original input scale. Forward instructions are counted from their
serialized list, without bounding the number of possible outcome histories. -/
namespace OwfCommit.EstimatorCircuit

open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open GuessCircuitCompile (Device Emits)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {X : Type} {r p m : X → ℕ} {u : X → Word} {D : ∀ x, Device (2^p x)}

theorem bits_poly (fit : Fits r u) (E : Emits r u D) :
    Poly r (fun x => (D x).word.bits) := by
  apply (size fit E.1).mono
  intro x
  exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)

theorem forward_poly (fit : Fits r u) (E : Emits r u D) :
    Poly r (fun x => (D x).word.forward.length) := by
  simpa only [List.length_map] using size fit (WordAlgorithmSequence.count fit E.2)

theorem budget_poly (fit : Fits r u) (P : Computes r u (digits p))
    (M : Computes r u (digits m)) (E : Emits r u D) :
    Poly r (fun x => budget (D x) (m x)) := by
  have h := size fit M
  have code := ((size fit P).add h).add (forward_poly fit E)
  have cmp := ((const r 4).mul h).add ((h.add (const r 1)).pow 3)
  exact ((code.add ((const r 2).mul h)).add cmp).add (const r 128)

end OwfCommit.EstimatorCircuit
