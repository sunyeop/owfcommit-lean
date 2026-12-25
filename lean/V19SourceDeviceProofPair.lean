import V19EndProofAssemble

/-! On each measured share use the active reflection test
and retain both the measured bit and the read index. -/
namespace OwfCommit.V19SourceDeviceProof
open V19EndProofRow (Data account path Rotates)
open Matrix V19FiniteGateSet
open V19EndProofScript (Row Script first copy)
open V19EndProofDetect (Marks Signs sector copied)
open V19EndProofReflect (diag)
open V19FlowProofPlan (eval)
open V19FlowProofLocal (action)
open V19ResponderProofLocal (eval_bind)
open V19EndProofEffects (obs)
open V19PhysicalReadout (system)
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
    eval (V19EndProofScript.run S k) 6 [] (obs test) =
      eval (action k S.prepare (fun _ => ())) 1 [] (fun _ =>
        ∑ b : Bool, (path (active D b) b)ᴴ * selectionProjector (test ∘ tag b ∘ system) * path (active D b) b) := by
  obtain ⟨_,s,a,b,r,o⟩ := sizes
  have same (a b) : S.report a b = V19EndProofRow.report (active D b) a b := by
    rw [h.post]
    funext y
    simp [V19EndProofRow.report,active,tag,pairLabel]
  unfold V19EndProofScript.run
  change eval _ (1+(1+(1+(1+(1+1))))) [] _ = _
  rw [eval_bind]
  congr 1
  funext x
  rw [eval_bind,h.sign k s]
  simp only [eval_bind,same]
  rw [h.accepted k a]
  simp only [h.sector k b,V19EndProofRow.collapsed (active D _) _ _ test none _ (h.turns _) (r _) o]
  rw [Fintype.sum_bool]
  simp only [ite_true,Bool.false_eq_true,ite_false,Matrix.mul_zero,Matrix.zero_mul,
    Finset.sum_const_zero,add_zero]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [path,V19EndProofRow.start,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rfl

end
end OwfCommit.V19SourceDeviceProof
