import V19RoutineProofStep

/-! Translate a time-limited counter evaluator into an ordinary reusable stack routine. -/
namespace OwfCommit.V19RoutineProofRun

open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofGrowth
open V19RoutineProofFlush V19RoutineProofRelease V19RoutineProofJoin
open V19RoutineProofMul V19RoutineProofSub V19RoutineProofLoop V19RoutineProofPair
open V19RoutineProofCompare V19RoutineProofVector V19RoutineProofCounter
open V19FairTapeMachine (CounterProgram)
open V19RoutineProofState
open V19RoutineProofStep
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable (P : CounterProgram) {X : Type} {r n k : X → ℕ} {u : X → Word}

theorem initial (input : Fits r u) (A : Computes r u (digits n)) :
    Computes r u (fun x => encode P (start P (n x))) := by
  apply go P input 0 (v := fun x i => if i = 0 then n x else 0)
  intro j
  by_cases h : j = 0
  · simpa only [ite_eq_left h] using A
  · simpa only [ite_eq_right h] using number input 0

theorem lastState (input : Fits r u) (A : Computes r u (digits n)) (K : Computes r u (digits k)) :
    Computes r u (fun x => encode P (atTime P (n x) (k x))) := by
  let states := fun x i => encode P (atTime P (n x) i)
  have step : Advances r k states := by
    have pn := (size input A).restrict (fun i : Range k => i.1)
    have pk := (size input K).restrict (fun i : Range k => i.1)
    have sum := pn.add (pk.mono (g := fun i : Range k => i.2.val) (fun i => i.2.isLt.le))
    have all := V19RoutineProofState.fits P (Q := fun i : Range k => atTime P (n i.1) i.2.val)
      sum (fun _ => small P _ _)
    apply (increment P all).output
    intro i
    simp only [states,atTime,advance]
  exact V19RoutineProofLoop.iterate (state := states) input (initial P input A) K step

theorem counter (input : Fits r u) (A : Computes r u (digits n)) (c d : ℕ) :
    Computes r u (digits fun x =>
      ((P.run (c*(n x+1)^d) (n x)).getD (0,c*(n x+1)^d)).1) := by
  have S := lastState P input A (fuel input A c d)
  have final := S.seq (V19RoutineProofState.read P (fits_of_computes S input)).1
  exact final.output fun x => congrArg ones (result P _ 0 (fun j => if j = 0 then n x else 0))

end OwfCommit.V19RoutineProofRun
