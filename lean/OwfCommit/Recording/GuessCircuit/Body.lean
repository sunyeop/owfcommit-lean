import OwfCommit.Recording.GuessCircuit.Paths
import OwfCommit.Extraction.SenderMemory.Detect
import OwfCommit.Extraction.TerminalTable.Budget

/-! The reversible parity phase and the verified and selected share measurements form three finite controller slots before readout. -/
namespace OwfCommit.GuessCircuitBody

open ClassicalInteraction Matrix FiniteGateSet
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (constant bind eval_bind eval_constant bounded_constant bounded_bind)
open MeasuredProgramLocal (action)
open SenderMemoryScript (Row first Static)
open SenderMemoryDetect (sector Marks Signs)
open SenderMemoryReflect (diag)
open GuessCircuitPaths (yes)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 2200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open TerminalTable (charge row_bound)

structure Body (p : ℕ) where
  verified : Row p
  phase : Row p
  selected : Row p

variable {p k : ℕ} (D : Body p)

def test (measure : Bool) : Plan Bool (2^p) k :=
  if measure then action k D.selected first else constant false

def run (measure : Bool) (read : Plan Bool (2^p) k) : Plan Bool (2^p) k :=
  bind (action k D.verified first) 1 fun ok =>
    if ok then
      bind (action k D.phase (fun _ => ())) 1 fun _ =>
        bind (test D measure) 1 fun _ => read
    else constant false

structure Implements (ok : Fin (2^p) → Bool) (U : Operator (2^p))
    (bit : Fin (2^p) → Bool) : Prop where
  verified : Marks D.verified ok
  phase : ∀ k, D.phase.env ≤ k → ∀ E : Operator (2^p),
    eval (action k D.phase (fun _ => ())) 1 [] (fun _ => E) = Uᴴ * E * U
  selected : Marks D.selected bit

structure Room (k : ℕ) : Prop where
  verify : D.verified.env ≤ k
  phase : D.phase.env ≤ k
  sector : D.selected.env ≤ k

def output (ok : Fin (2^p) → Bool) (U : Operator (2^p)) (bit : Fin (2^p) → Bool)
    (measure : Bool) (E : Operator (2^p)) :=
  let V := U * selectionProjector ok
  if measure then ∑ b : Bool, let T := sector bit b * V; Tᴴ * E * T
  else Vᴴ * E * V

variable {ok bit : Fin (2^p) → Bool} {U : Operator (2^p)}

theorem right (v : Fin (2^p) → Bool) : sector v true = selectionProjector v := by
  apply congrArg selectionProjector
  funext i
  cases v i <;> rfl

theorem evaluate (h : Implements D ok U bit) (r : Room D k) (measure : Bool)
    (read : Plan Bool (2^p) k) :
    eval (run D measure read) 4 [] yes =
      output ok U bit measure (eval read 1 [] yes) := by
  unfold run
  change eval _ (1+(1+(1+1))) [] _ = _
  rw [eval_bind,h.verified k r.verify,Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false,eval_constant,yes]
  rw [eval_bind,h.phase k r.phase,eval_bind,right]
  cases measure
  · simp only [test,Bool.false_eq_true,ite_false,eval_constant,output,
      Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  · rw [test,ite_eq_left rfl,h.selected k r.sector]
    simp only [output,ite_true,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      Matrix.mul_zero,Matrix.zero_mul,add_zero]

def cost : ℕ := charge D.verified + charge D.phase + charge D.selected

structure Clean : Prop where
  verified : ∀ i, D.verified.blank i = finProdFinEquiv (i,0)
  phase : ∀ i, D.phase.blank i = finProdFinEquiv (i,0)
  selected : ∀ i, D.selected.blank i = finProdFinEquiv (i,0)

theorem room (h : cost D ≤ k) : Room D k := by
  unfold cost charge at h
  constructor <;> omega

theorem bounded (empty : Clean D) (h : cost D ≤ k) (measure : Bool)
    (read : Plan Bool (2^p) k) (last : Bounded read 1) :
    Bounded (run D measure read) 4 := by
  unfold cost at h
  have v := row_bound (W := D.verified) (k := k) first empty.verified (by omega)
  have a := row_bound (W := D.phase) (k := k) (fun _ => ()) empty.phase (by omega)
  have s : Bounded (test (k := k) D measure) 1 := by
    cases measure
    · exact bounded_constant 1 false
    · exact row_bound first empty.selected (by omega)
  unfold run
  apply bounded_bind (s := 3) _ 1 _ v
  intro b
  cases b
  · exact bounded_constant 3 false
  · exact bounded_bind _ 1 _ a (fun _ => bounded_bind _ 1 _ s (fun _ => last))

section Construction

open StackProgramCode StackProgramUnary
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open SenderMemorySign (Uniform)
open SenderMemoryDetect (detector processor)
open TerminalTable (charge_code)

variable {X : Type} {r q : X → ℕ} {u : X → Word}
    {V : ∀ x, Body (q x)}

structure Built (r : X → ℕ) (u : X → Word) (V : ∀ x, Body (q x)) : Prop where
  verified : Static r u (fun x => (V x).verified)
  phase : Static r u (fun x => (V x).phase)
  selected : Static r u (fun x => (V x).selected)

theorem cost_code (input : Fits r u) (H : Built r u V) :
    Computes r u (digits fun x => cost (V x)) :=
  plus input (plus input (charge_code input H.verified) (charge_code input H.phase))
    (charge_code input H.selected)

theorem Built.clean (H : Built r u V) (x : X) : Clean (V x) :=
  ⟨H.verified.blank x,H.phase.blank x,H.selected.blank x⟩

theorem build (input : Fits r u) (R : Computes r u (digits r)) (Q : Computes r u (digits q))
    (ok sign bit : ∀ x, Fin (2^q x) → Bool)
    (V : Uniform r u (fun x => ok x ∘ basis _))
    (S : Uniform r u (fun x => sign x ∘ basis _))
    (B : Uniform r u (fun x => bit x ∘ basis _)) :
    ∃ D : ∀ x, Body (q x), Built r u D ∧ ∀ x, Implements (D x) (ok x) (diag (sign x)) (bit x) := by
  obtain ⟨a,ha,ea⟩ := detector input R Q ok V
  obtain ⟨b,hb,eb⟩ := processor input R Q sign S
  obtain ⟨c,hc,ec⟩ := detector input R Q bit B
  exact ⟨fun x => ⟨a x,b x,c x⟩,⟨ha,hb,hc⟩,fun x => ⟨ea x,eb x,ec x⟩⟩

end Construction

end
end OwfCommit.GuessCircuitBody
