import V19RoutineProofState

/-! Compile each counter instruction and dispatch on the saved program position. -/
namespace OwfCommit.V19RoutineProofStep

open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofJoin
open V19RoutineProofMul V19RoutineProofSub V19RoutineProofLoop V19RoutineProofPair
open V19RoutineProofCompare V19RoutineProofVector V19RoutineProofCounter
open V19FairTapeMachine (CounterProgram)
open V19RoutineProofState
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : CounterProgram) {X : Type} {r : X → ℕ} {u : X → Word}

theorem go (input : Fits r u) (i : Label P) {v : X → Reg P → ℕ}
    (cells : ∀ j, Computes r u (digits fun x => v x j)) :
    Computes r u (fun x => encode P (active P i (v x))) :=
  build P (Q := fun x => active P i (v x)) input
    (number input 0) (number input (i.val+1)) cells

theorem replace_reg {v : X → Reg P → ℕ} {a : X → ℕ} (j : Reg P)
    (cells : ∀ i, Computes r u (digits fun x => v x i))
    (newVal : Computes r u (digits a)) (i : Reg P) :
    Computes r u (digits fun x => Function.update (v x) j (a x) i) := by
  by_cases e : i = j
  · simpa only [e,Function.update_self] using newVal
  · simpa only [Function.update_of_ne e] using cells i

variable {Q : X → State P}

theorem command (input : Fits r (fun x => encode P (Q x))) (i : Option (Label P)) :
    Computes r (fun x => encode P (Q x)) (fun x => encode P (op P i (Q x))) := by
  let stream := fun x => encode P (Q x)
  have cells := (V19RoutineProofState.read P input).2.2
  cases i with
  | none => exact identity r stream
  | some i =>
    cases e : P.table i with
    | halt j =>
      simp only [op,e]
      exact build P (Q := fun x => ⟨none,(Q x).regs,(Q x).regs j⟩)
        input (cells j) (number input 0) cells
    | inc j l =>
      simp only [op,e]
      exact go P input l (replace_reg P j cells (plus input (cells j) (number input 1)))
    | dec j z l =>
      have empty := go P input z cells
      have pos := go P input l (replace_reg P j cells (minus input (cells j) (number input 1)))
      apply (eqWord input (cells j) (number input 0) empty pos).output
      intro x
      simp only [op,e]
      split <;> rfl

theorem increment (input : Fits r (fun x => encode P (Q x))) :
    Computes r (fun x => encode P (Q x)) (fun x => encode P (step P (Q x))) :=
  finite_select (idx := fun x => (Q x).pc) (v := fun i x => encode P (op P i (Q x)))
    input (tag_injective P) (V19RoutineProofState.read P input).2.1 (command P input)

end OwfCommit.V19RoutineProofStep
