import OwfCommit.Extraction.SenderMemory.Assemble

/-! On each measured share use the active reflection test
and retain both the measured bit and the read index. -/
namespace OwfCommit.SourceCircuit
open SenderMemoryRow (Data account path Rotates)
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


variable {p d k : ℕ}
abbrev PairData (p d : ℕ) := Data p (p+1) d

def tag (b : Bool) (j : Fin (2^p)) : Option (Bits (p+1)) :=
  some (Fin.cons b ((basis _).symm j))

variable (D : PairData p d)

def active (b : Bool) : PairData p d :=
  { D with target := b, answer := tag b }

def pairLabel (a b : Bool) (y : Bits p) : Option (Bits (p+1)) :=
  if a && D.pick (!b) (basis _ y) then some (Fin.cons b y) else none

structure PairChecks (S : Script p (p+1)) : Prop where
  sign : Signs S.phase D.phase
  accepted : Marks S.accepted D.accepted
  sector : Marks S.sector (D.pick true)
  turns : ∀ b, Rotates (active D b) (S.reflect b) b
  post : S.report = pairLabel D

theorem pair_eval (S : Script p (p+1)) (h : PairChecks D S) (sizes : account S k)
    (test : Option (Bits (p+1)) → Bool) (none : test none = false) :
    eval (SenderMemoryScript.run S k) 6 [] (obs test) =
      eval (action k S.prepare (fun _ => ())) 1 [] (fun _ =>
        ∑ b : Bool, (path (active D b) b)ᴴ * selectionProjector (test ∘ tag b ∘ system) * path (active D b) b) := by
  obtain ⟨_,s,a,b,r,o⟩ := sizes
  have same (a b) : S.report a b = SenderMemoryRow.report (active D b) a b := by
    rw [h.post]
    funext y
    simp [SenderMemoryRow.report,active,tag,pairLabel]
  unfold SenderMemoryScript.run
  change eval _ (1+(1+(1+(1+(1+1))))) [] _ = _
  rw [eval_bind]
  congr 1
  funext x
  rw [eval_bind,h.sign k s]
  simp only [eval_bind,same]
  rw [h.accepted k a]
  simp only [h.sector k b,SenderMemoryRow.collapsed (active D _) _ _ test none _ (h.turns _) (r _) o]
  rw [Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false,Matrix.mul_zero,Matrix.zero_mul,
    Finset.sum_const_zero,add_zero]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [path,SenderMemoryRow.start,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rfl

end
end OwfCommit.SourceCircuit
