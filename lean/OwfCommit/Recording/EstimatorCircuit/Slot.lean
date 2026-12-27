import OwfCommit.Recording.EstimatorCircuit.Plan
import OwfCommit.Recording.TrialWires.Port
import OwfCommit.Recording.ResponseSampler.Data




/-! Reassociate the qubit count when the caller allocates the auxiliary
workspace as two slots. The command stream and all histories are unchanged. -/
namespace OwfCommit.EstimatorCircuit
open ClassicalInteraction TrialSubspace RepairOperation
open CoherentSimulationPad (port zeros)
open TrialWireValid (start)
open GuessCircuitCompile (Device)
open HeavySourceEstimate (estimator)
open StackProgramCode (Word)
open ResponseSamplerData (Serves)
open VerifierInputLoad (gatesOf)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

section Transport
variable {α : Type} {D Q d k t : ℕ} (dim : D = Q) (C : Run α D k t)

def adjust : Run α Q k t := dim ▸ C

theorem adjusted {e : Fin d ↪ Fin D} {e' : Fin d ↪ Fin Q}
    [Fintype α] (J : Instrument α d)
    (h : Exact e C.plan t J) (eq : ∀ i, Fin.cast dim (e i) = e' i) :
    Exact e' (adjust dim C).plan t J := by
  subst Q
  have h' : e = e' := by ext i : 1; exact eq i
  subst e'
  exact h

theorem same_code (h : List (Bits k)) :
    gatesOf ((adjust dim C).plan.word h) = gatesOf (C.plan.word h) := by subst Q; rfl

theorem same_answer (h : List (Bits k)) :
    (adjust dim C).plan.output h = C.plan.output h := by subst Q; rfl

end Transport

section Uniform
variable {X : Type} {r k t d q : X → ℕ} {u : X → Word} {α : X → Type}
    {enc : ∀ x, α x → Word}
    {C : ∀ x, Run (α x) (d x) (k x) (t x)}

theorem adjust_serves (dim : ∀ x, d x = q x)
    (U : Serves r u (fun x => (C x).plan) t enc) :
    Serves r u (fun x => (adjust (dim x) (C x)).plan) t enc where
  command a h H L e := by
    simp only [same_code]
    exact U.command a h H L e
  output a h H L e := by
    simp only [same_answer]
    exact U.output a h H L e

end Uniform

variable {p j g k : ℕ} (D : Device (2^p)) (ok : D.word.bits+4 ≤ j+2+(g+2))
    (time : budget D (j+2+(g+2)) ≤ k)

theorem dim_slot (p j g : ℕ) : 2^(p+(j+2+(g+2))) = (2^(p+j+2+(g+2)) : ℕ) := by
  simp only [Nat.add_assoc]

def slot (j g : ℕ) (ok : D.word.bits+4 ≤ j+2+(g+2)) (time : budget D (j+2+(g+2)) ≤ k)
    (pairs : ℕ) : Run (Option (Fin (2*(pairs+1)+1))) (2^(p+j+2+(g+2))) k (estimateTicks pairs) :=
  adjust (dim_slot p j g) (program D ok time pairs)

theorem exact_slot (pairs : ℕ) :
    Exact (start (p := p) rfl j g) (slot D j g ok time pairs).plan
      (estimateTicks pairs) (estimator D.dilation pairs) := by
  refine adjusted (dim_slot p j g) _ _ (exact_program D ok time pairs) ?_
  intro i
  exact Fin.ext (congrArg Fin.val (TrialWirePort.aligned (p := p) rfl j g i)).symm

end
end OwfCommit.EstimatorCircuit
