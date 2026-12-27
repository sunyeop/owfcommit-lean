import OwfCommit.Arguments.Initialization.Script

/-! The fine measurement instrument retains a separate path for each
sequence of observed labels, even when two paths share a public report. -/
namespace OwfCommit.ProverInitializationMeasure

open ClassicalInteraction Matrix ProverInstruments FiniteGateSet
open AdaptivePath (Tree)
open SimulationBranchTree (traces)
open ProverInitializationScript (Script History label probe)
open HeavyParentInstrument (keepDependent keepDependent_branch measured_keepDependent)
open PreKeyInstrument (measured)
open SourceInstrument (measured_sample)
open InstrumentComposition (sample sample_branch)
open MeasuredGateError (kraus)
open SharedOpening (Word)
open scoped Classical Kronecker
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {d k : ℕ} {X : Type}

def Law (A : Script d k X) (T : Tree (History k) d) (q : State d → PMF (X × State d)) :=
  ∃ I : Instrument T.Path d,
    (∀ p (ρ : JointOperator d 1), I.branch p ρ =
      let K := extendReference d 1 (T.product p)
      K * ρ * Kᴴ) ∧
    ∀ σ, (measured I σ).map (fun z => (A.value (T.outcome z.1),z.2)) = q σ

theorem leaf (A : Script d k X) (h : History k) :
    Law A (.leaf h) (fun σ => PMF.pure (A.value h,σ)) := by
  refine ⟨sample (PMF.pure ()) d,?_,?_⟩
  · intro p ρ
    have one : extendReference d 1 (1 : Operator d) = 1 := Matrix.one_kronecker_one
    change (sample (PMF.pure ()) d).branch (p : Unit) ρ = _
    have eq : (p : Unit) = () := Subsingleton.elim (α := Unit) _ _
    simp [sample_branch,eq,Tree.product,one]
  · intro σ
    rw [measured_sample,PMF.pure_map,PMF.pure_map]
    rfl

private theorem extend_mul (A B : Operator d) :
    extendReference d 1 (A * B) = extendReference d 1 A * extendReference d 1 B := by
  change (A * B) ⊗ₖ (1 : Operator 1) = (A ⊗ₖ (1 : Operator 1)) * (B ⊗ₖ (1 : Operator 1))
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem probe_branch (W : Word d d) (i : Fin (2^W.env)) (ρ : JointOperator d 1) :
    (probe W).branch i ρ =
      let K := extendReference d 1 (kraus d (2^W.env) W.columns i)
      K * ρ * Kᴴ := by
  simp [probe,Word.record,MeasuredGateError.action,Instrument.branch]

theorem step (A : Script d k X) (W : Word d d)
    (T : Fin (2^W.env) → Tree (History k) d)
    (q : Fin (2^W.env) → State d → PMF (X × State d))
    (ok : ∀ i, Law A (T i) (q i)) :
    Law A (.step (kraus d (2^W.env) W.columns) T)
      (fun σ => (measured (probe W) σ).bind fun p => q p.1 p.2) := by
  unfold Law at ok
  choose J path measured_eq using ok
  refine ⟨keepDependent (probe W) J,?_,?_⟩
  · rintro ⟨i,p⟩ ρ
    rw [keepDependent_branch,path,probe_branch]
    simp only [Tree.product,extend_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  · intro σ
    rw [measured_keepDependent,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext ⟨i,τ⟩
    rw [PMF.map_comp]
    exact measured_eq i τ

theorem trace (A : Script d k X) (t : ℕ) (h : History k) :
    Law A (traces A.plan t h) (A.runAt t h) := by
  induction t generalizing h with
  | zero => exact leaf A h
  | succ t ih =>
    rw [traces]
    have eq : A.runAt (t+1) h = fun σ =>
        match A.plan.word h with
        | none => A.runAt t (h ++ [fun _ : Fin k => false]) σ
        | some W => (measured (probe W) σ).bind fun p =>
          A.runAt t (h ++ [label k p.1]) p.2 := by
      funext σ
      rw [Script.runAt]
      rfl
    rw [eq]
    cases A.plan.word h with
    | none => exact ih _
    | some W =>
      let v := fun i : Fin (2^W.env) => h ++ [label k i]
      exact step A W (fun i => traces A.plan t (v i)) (fun i => A.runAt t (v i)) (fun i => ih _)

end
end OwfCommit.ProverInitializationMeasure
