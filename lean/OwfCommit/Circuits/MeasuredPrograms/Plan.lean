import OwfCommit.Simulation.Coherent.Pad

/-! Adaptive programs with typed classical results. Pull an arbitrary final observable through each measured word. -/
namespace OwfCommit.MeasuredProgramPlan

open ClassicalInteraction Matrix FiniteGateSet
open RoundSchedulePlan (pad)
open CoherentSimulationPad (slice)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

structure Plan (α : Type) (d k : ℕ) where
  word : List (Bits k) → Option (SharedOpening.Word d d)
  output : List (Bits k) → α

variable {α : Type} {d k : ℕ} (P : Plan α d k)

def eval (t : ℕ) (hist : List (Bits k)) (E : α → Operator d) : Operator d :=
  match t with
  | 0 => E (P.output hist)
  | t+1 =>
    match P.word hist with
    | none => eval t (hist ++ [fun _ : Fin k => false]) E
    | some W => ∑ i : Fin (2^W.env),
      (slice W i)ᴴ * eval t (hist ++ [pad k ((basis W.env).symm i)]) E * slice W i

def Bounded (t : ℕ) : Prop :=
  ∀ h : List (Bits k), h.length < t → ∀ W, P.word h = some W →
    (∀ i, W.blank i = finProdFinEquiv (i,0)) ∧ W.env ≤ k ∧ W.gates.length ≤ k

def probability (t : ℕ) (y : α) (j : Fin d) : ℝ :=
  (eval P t [] (fun x => if x = y then 1 else 0) j j).re

def detect (test : α → Bool) : RoundSchedulePlan.Plan d k :=
  ⟨P.word,fun h => test (P.output h)⟩

end

end OwfCommit.MeasuredProgramPlan
