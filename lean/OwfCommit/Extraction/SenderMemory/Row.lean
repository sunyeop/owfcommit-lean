import OwfCommit.Extraction.SenderMemory.Detect
import OwfCommit.Extraction.SenderMemory.Blocks
import OwfCommit.Extraction.TerminalTable.Budget

/-! Compose the six pullback laws. Rejected branches contribute zero
for every terminal test under consideration. -/
namespace OwfCommit.SenderMemoryRow
open Matrix FiniteGateSet
open SenderMemoryScript (Row Script first copy)
open SenderMemoryDetect (Marks Signs sector copied)
open SenderMemoryReflect (diag)
open MeasuredProgramPlan (eval)
open MeasuredProgramLocal (action)
open ResponseSamplerLocal (eval_bind)
open SenderMemoryEffects (obs)
open PhysicalReadout (system)
open EdgeDephasing (selectionProjector)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
local notation "ins" => ProverResponseLaw.insert

variable {p v d k : ℕ}

structure Data (p v d : ℕ) where
  init : Fin (2^p) ↪ Fin (2^p * d)
  U : Operator (2^p * d)
  accepted : Fin (2^p) → Bool
  pick : Bool → Fin (2^p) → Bool
  phase : Fin (2^p) → Bool
  target : Bool
  answer : Fin (2^p) → Option (Bits v)
  consistent : ∀ b i, pick b i = (accepted i && (pick true i == b))

variable (D : Data p v d)

def report (a b : Bool) (y : Bits p) : Option (Bits v) :=
  if a && (if b = D.target then D.pick (!b) (basis _ y) else true) then D.answer (basis _ y) else none

def start (b : Bool) :=
  sector (D.pick true) b * sector D.accepted true * diag D.phase

def channel (b : Bool) :=
  (if b = D.target then D.U else 1) * ins D.init

def keep (b : Bool) : Operator (2^p*d) :=
  if b = D.target then selectionProjector (D.pick (!b) ∘ system) else 1

def path (b : Bool) := keep D b * (channel D b * start D b)

def account (S : Script p v) (k : ℕ) :=
  S.prepare.env ≤ k ∧ S.phase.env ≤ k ∧ S.accepted.env ≤ k ∧ S.sector.env ≤ k ∧
    (∀ b, (S.reflect b).env ≤ k) ∧ p ≤ k

def Rotates (W : Row p) (b : Bool) : Prop :=
  ∀ k, W.env ≤ k → ∀ f : Fin (2^p) → Bool,
    eval (action k W (fun _ => ())) 1 [] (fun _ => selectionProjector f) =
      (channel D b)ᴴ * selectionProjector (f ∘ system) * channel D b

structure Checks (S : Script p v) : Prop where
  sign : Signs S.phase D.phase
  accepted : Marks S.accepted D.accepted
  sector : Marks S.sector (D.pick true)
  turns : ∀ b, Rotates D (S.reflect b) b
  post : S.report = report D

theorem answered (a b : Bool) (test : Option (Bits v) → Bool) (none : test none = false) :
    selectionProjector ((test ∘ report D a b ∘ (basis _).symm) ∘ (system (p := d))) =
      if a then (keep D b)ᴴ * selectionProjector (test ∘ D.answer ∘ system) * keep D b
      else 0 := by
  cases a
  · simp [selectionProjector,report,none]
  by_cases h : b = D.target
  · simp only [keep,ite_eq_left h,ite_true,selectionProjector,Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    simp only [Function.comp_apply,report,Equiv.apply_symm_apply,ite_eq_left h,Bool.true_and]
    simp only [Pi.star_apply]
    have aux (w : Bool) :
        (if test (if w then D.answer (system i) else Option.none) then (1:ℂ) else 0) =
        (star (if w then 1 else 0) * if test (D.answer (system i)) then 1 else 0) *
          if w then 1 else 0 := by
      cases w <;> simp [none]
    exact aux (D.pick (!b) (system i))
  · simp [selectionProjector,report,keep,h]

theorem collapsed (a b : Bool) (test : Option (Bits v) → Bool) (none : test none = false)
    (W : Row p) (h : Rotates D W b) (fits : W.env ≤ k) (out : p ≤ k) :
    eval (action k W (fun _ => ())) 1 [] (fun _ =>
      eval (action k (copy p) (report D a b)) 1 [] (obs test)) =
      if a then (channel D b)ᴴ *
        ((keep D b)ᴴ * selectionProjector (test ∘ D.answer ∘ system) * keep D b) * channel D b
      else 0 := by
  simp only [copied _ _ out]
  rw [h k fits,answered D a b test none]
  cases a <;> simp

theorem evaluate (S : Script p v) (h : Checks D S) (sizes : account S k)
    (test : Option (Bits v) → Bool) (none : test none = false) :
    eval (SenderMemoryScript.run S k) 6 [] (obs test) =
      eval (action k S.prepare (fun _ => ())) 1 [] (fun _ =>
        ∑ b : Bool, (path D b)ᴴ * selectionProjector (test ∘ D.answer ∘ system) * path D b) := by
  obtain ⟨_,s,a,b,r,o⟩ := sizes
  unfold SenderMemoryScript.run
  change eval _ (1+(1+(1+(1+(1+1))))) [] _ = _
  rw [eval_bind]
  congr 1
  funext x
  rw [eval_bind,h.sign k s]
  simp only [eval_bind,h.post]
  rw [h.accepted k a]
  simp only [h.sector k b,collapsed D _ _ test none _ (h.turns _) (r _) o]
  rw [Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false,Matrix.mul_zero,Matrix.zero_mul,
    Finset.sum_const_zero,add_zero]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [path,start,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end
end OwfCommit.SenderMemoryRow
