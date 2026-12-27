import OwfCommit.Extraction.CHV.QueryStrategy

/-! Push the target schedule through its uniform-target law before evaluating
the extraction probability. The pre-output strategy receives just the bits
of its target and the public context. -/
namespace OwfCommit.CHVTargetAverage
open scoped Classical ENNReal
noncomputable section

private theorem bind_real {A : Type} [Fintype A] (p : PMF A) (h : A → PMF Bool) :
    ((p.bind h) true).toReal = ∑ a, (p a).toReal * ((h a) true).toReal := by
  rw [PMF.bind_apply,tsum_fintype, ENNReal.toReal_sum
    (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((h a).apply_ne_top true))]
  simp only [ENNReal.toReal_mul]

theorem average {d : ℕ} {Λ : ℝ} {Y : Type} [Fintype Y] [Nonempty Y]
    (P : NativeSourceInversion.TargetSchedule d Λ) (target : P.Context → Y)
    (uniform : ∀ i, ((PMF.uniformOfFintype (P.Seed i)).bind fun s =>
      (PMF.uniformOfFintype (P.Tag i)).map fun t => target ⟨i,s,t⟩) = PMF.uniformOfFintype Y)
    (game : Fin P.contexts → Y → PMF Bool) :
    (∑ v, P.weight v * ((game v.1 (target v)) true).toReal) =
      ((P.contextLaw.bind fun i => (PMF.uniformOfFintype Y).bind (game i)) true).toReal := by
  rw [bind_real, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [← uniform i,PMF.bind_bind,bind_real,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [PMF.bind_map,bind_real,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp [NativeSourceInversion.TargetSchedule.weight,mul_assoc]

end
end OwfCommit.CHVTargetAverage
