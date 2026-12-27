import OwfCommit.Circuits.Ancillas.Simple
import OwfCommit.Extraction.CHV.StartupRouting

/-!
# Matrix entries of an unguarded fresh-register action

There is just one possible history at classical width zero. Reindex the
source outcomes by the terminal work value, retaining every subnormalized
joint branch and the actual value passed to the observer.
-/
namespace OwfCommit.FreshAncilla.Simple

open ClassicalInteraction Matrix
open CircuitContinuation (After follow)
open CircuitDefer (path advance start blank enabled Op)
open CHVStartupWirePadding (pairBasis)
open FiniteGateSet (basis)
open SharedOpening (decodeReport)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 2600

variable {q r : ℕ} (A : Simple q)

private theorem empty (x : Bits 0) : x = blank 0 := funext fun i => Fin.elim0 i

def outcome : Fin (2^A.work) ≃ Fin A.run.outcomes where
  toFun u := (results A.work 0).symm (u,blank 0)
  invFun i := (results A.work 0 i).1
  left_inv u := by simp only [Equiv.apply_symm_apply]
  right_inv i := by
    apply (results A.work 0).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext rfl (empty _).symm

theorem path_body (h : Bits 0) : path A.body h = SimulatorCost.run A.gates := by
  rw [empty h]
  simp [path,body,advance,Op.kraus,Op.previous,start,enabled]

def column (u : Fin (2^A.work)) : Operator (2^q) :=
  (SimulatorCost.run A.gates).submatrix (fun i => pairBasis q A.work (i,u))
    (fun j => pairBasis q A.work (j,0))

theorem report (u : Fin (2^A.work)) :
    A.run.report (A.outcome u) = decodeReport (A.answer ((basis A.work).symm u)) := by
  have eq : bits u (blank 0) = (basis A.work).symm u := by
    funext i
    exact Fin.append_left _ _ i
  change (action A.body A.valid _).report ((results A.work 0).symm (u,blank 0)) = _
  rw [report_result,eq]
  rfl

theorem kraus (u : Fin (2^A.work)) (a : Fin 1) :
    A.run.instrument.kraus (A.outcome u) a = A.column u := by
  simp only [run,outcome,action,Equiv.coe_fn_mk,Equiv.apply_symm_apply,
    slice,path_body,column]

theorem kraus_entry (u : Fin (2^A.work)) (i j : Fin (2^q)) :
    A.run.instrument.kraus (A.outcome u) (0 : Fin 1) i j =
      SimulatorCost.run A.gates (pairBasis q A.work (i,u)) (pairBasis q A.work (j,0)) := by
  rw [kraus]
  rfl

theorem branch (u : Fin (2^A.work)) (ρ : JointOperator (2^q) r) :
    A.run.instrument.branch (A.outcome u) ρ =
      let K := extendReference (2^q) r (A.column u)
      K * ρ * Kᴴ := by
  change (action A.body A.valid _).instrument.branch
    ((results A.work 0).symm (u,blank 0)) ρ = _
  rw [branch_result,slice,path_body]
  rfl

theorem follow_run (K : After (2^q) r) (ρ : JointOperator (2^q) r) :
    follow A.run K ρ =
      ∑ u, K (decodeReport (A.answer ((basis A.work).symm u)))
        (A.run.instrument.branch (A.outcome u) ρ) := by
  unfold follow
  rw [← A.outcome.sum_comp]
  simp only [report]

theorem stopped_column (q : ℕ) (u : Fin (2^(stopped q).work)) :
    (stopped q).column u = 1 := by
  have hu : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst u
  ext i j : 1
  change (1 : Operator (2^(q+0))) (pairBasis q 0 (i,0)) (pairBasis q 0 (j,0)) = _
  simp only [Matrix.one_apply,(pairBasis q 0).injective.eq_iff,Prod.mk.injEq,and_true]

end
end OwfCommit.FreshAncilla.Simple
