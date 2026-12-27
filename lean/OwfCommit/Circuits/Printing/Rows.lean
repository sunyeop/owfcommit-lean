import OwfCommit.Circuits.Printing.RowsBase

/-!
# Private posteriors and classical reports under work-row matching

Every matched result has the same unnormalized branch, including when
an external reference is retained. The injection transports the entire
probability law, preserving normalized private posteriors on each result.
-/
namespace OwfCommit.PrintedCircuit.Static.Rows
open Matrix ClassicalInteraction ProverInstruments
open FreshAncilla (Simple action)
open FiniteGateSet (basis)
open CircuitContinuation (Report Equivalent follow)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
set_option maxRecDepth 2700

variable {q r : ℕ} {S T : Simple q}

theorem branch_row (A : Simple q) (t : Bits A.work → Report) (ρ : State (2^q))
    (i : Fin (2^A.work)) :
    (action A.body A.valid t).branch ρ (A.outcome i) =
      A.column i * ρ.density * (A.column i)ᴴ := by
  change (∑ k : Fin 1, A.run.instrument.kraus (A.outcome i) k * ρ.density *
    (A.run.instrument.kraus (A.outcome i) k)ᴴ) = _
  simp only [Simple.kraus,Finset.univ_unique,Finset.sum_singleton]

theorem joint_row (A : Simple q) (t : Bits A.work → Report)
    (i : Fin (2^A.work)) (ρ : JointOperator (2^q) r) :
    (action A.body A.valid t).instrument.branch (A.outcome i) ρ =
      let K := extendReference (2^q) r (A.column i)
      K * ρ * Kᴴ := A.branch i ρ

def place {S T : Simple q} (e : Fin (2^S.work) ↪ Fin (2^T.work)) :
    Fin S.run.outcomes ↪ Fin T.run.outcomes :=
  S.outcome.symm.toEmbedding.trans (e.trans T.outcome.toEmbedding)

theorem place_row {e : Fin (2^S.work) ↪ Fin (2^T.work)} (i : Fin (2^S.work)) :
    place (S := S) (T := T) e (S.outcome i) = T.outcome (e i) := by
  change T.outcome (e (S.outcome.symm (S.outcome i))) = _
  rw [Equiv.symm_apply_apply]

namespace Match

variable {e : Fin (2^S.work) ↪ Fin (2^T.work)} (H : Match S T e)
  (t : Bits S.work → Report) (u : Bits T.work → Report)

include H

theorem joint (i : Fin (2^S.work)) (ρ : JointOperator (2^q) r) :
    (action T.body T.valid u).instrument.branch (T.outcome (e i)) ρ =
      (action S.body S.valid t).instrument.branch (S.outcome i) ρ := by
  rw [joint_row,joint_row,H.on]

theorem branch (ρ : State (2^q)) (i : Fin (2^S.work)) :
    (action T.body T.valid u).branch ρ (T.outcome (e i)) =
      (action S.body S.valid t).branch ρ (S.outcome i) := by
  rw [branch_row,branch_row,H.on]

theorem mass (ρ : State (2^q)) (i : Fin (2^S.work)) :
    (action T.body T.valid u).outcomeLaw ρ (T.outcome (e i)) =
      (action S.body S.valid t).outcomeLaw ρ (S.outcome i) := by
  simp only [Action.outcomeLaw,PMF.ofFintype_apply,Action.weight,H.branch t u ρ i]

theorem zero (ρ : State (2^q)) (j : Fin (2^T.work)) (bad : j ∉ Set.range e) :
    (action T.body T.valid u).outcomeLaw ρ (T.outcome j) = 0 := by
  simp [Action.outcomeLaw,Action.weight,branch_row,H.off j bad]

theorem posterior (ρ : State (2^q)) (i : Fin (2^S.work)) :
    (action T.body T.valid u).posterior ρ (T.outcome (e i)) =
      (action S.body S.valid t).posterior ρ (S.outcome i) := by
  have ext (a b : State (2^q)) (same : a.density = b.density) : a = b := by
    cases a
    cases b
    cases same
    rfl
  apply ext
  simp only [Action.posterior,Action.weight,H.branch t u ρ i]

theorem outcome_law (ρ : State (2^q)) :
    (action T.body T.valid u).outcomeLaw ρ =
      ((action S.body S.valid t).outcomeLaw ρ).map (place (S := S) (T := T) e) := by
  ext k
  obtain ⟨j,rfl⟩ := T.outcome.surjective k
  by_cases ok : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := ok
    rw [H.mass t u ρ i,PMF.map_apply,tsum_eq_single (S.outcome i)]
    · exact (ite_eq_left (place_row (S := S) (T := T) (e := e) i).symm).symm
    · intro l ne
      exact ite_eq_right fun eq => ne ((place (S := S) (T := T) e).injective
        (eq.symm.trans (place_row (S := S) (T := T) (e := e) i).symm))
  · rw [H.zero u ρ j ok,PMF.map_apply,tsum_fintype]
    symm
    apply Finset.sum_eq_zero
    intro l _
    obtain ⟨i,rfl⟩ := S.outcome.surjective l
    exact ite_eq_right fun eq => ok ⟨i,T.outcome.injective
      ((place_row (S := S) (T := T) (e := e) i).symm.trans eq.symm)⟩

variable (agree : ∀ i, t ((basis _).symm i) = u ((basis _).symm (e i)))

include agree

theorem equivalent :
    Equivalent (action S.body S.valid t) (action T.body T.valid u) := by
  intro r K z ρ
  let F := fun a (L : Operator (2^q)) =>
    K a (extendReference _ r L * ρ * (extendReference _ r L)ᴴ)
  let A := action S.body S.valid t
  let B := action T.body T.valid u
  refine (S.outcome.sum_comp (fun i => K (A.report i) (A.instrument.branch i ρ))).symm.trans ?_
  refine Eq.trans ?_ (T.outcome.sum_comp (fun j => K (B.report j) (B.instrument.branch j ρ)))
  simp only [A,B,report_row,joint_row]
  exact H.sum_rows (fun i => F (t ((basis _).symm i))) (fun j => F (u ((basis _).symm j)))
    (fun i _ => by rw [agree i]) (fun _ => by simp [F,z])

theorem run_eq (ρ : State (2^q)) :
    (action S.body S.valid t).run ρ = (action T.body T.valid u).run ρ := by
  rw [Action.run,Action.run,H.outcome_law t u ρ,PMF.map_comp]
  apply congrArg (fun f => ((action S.body S.valid t).outcomeLaw ρ).map f)
  funext k
  obtain ⟨i,rfl⟩ := S.outcome.surjective k
  simp only [Function.comp_apply,place_row,report_row,agree i,H.posterior t u ρ i]

theorem selected (test : Report → Bool) (ρ : JointOperator (2^q) r) :
    CircuitDefer.selected (action S.body S.valid t) test ρ =
      CircuitDefer.selected (action T.body T.valid u) test ρ :=
  Equivalent.selected (H.equivalent t u agree) test ρ

end Match
end
end OwfCommit.PrintedCircuit.Static.Rows
