import V19OrderedPublic

/-! A single inverter samples the component and repetition with the public
fixed-length coins. Its inversion experiment is the padded average of the
individual experiments, even when different copies have different success. -/
namespace OwfCommit.V19HeavyPooledInversion

open V19PendingSelection V19PublicKey
open scoped Classical ENNReal
noncomputable section

def experiment {n m : ℕ} (f : Bits n → Bits m) (read : Bits m → PMF (Option (Bits n))) : PMF Bool :=
  (PMF.uniformOfFintype (Bits n)).bind fun x => (read (f x)).map fun
    | none => false
    | some y => decide (f y = f x)

private theorem padded_experiment {n m k : ℕ} (f : Bits n → Bits m)
    (read : Fin k → Bits m → PMF (Option (Bits n))) :
    experiment f (fun y => paddedTrial none (fun i => read i y)) =
      paddedTrial false (fun i => experiment f (read i)) := by
  unfold experiment paddedTrial
  simp only [PMF.map_bind]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext o
  cases o with
  | none => simp [PMF.pure_map,PMF.bind_const]
  | some i => rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
private abbrev A := V19Grid.schedule I.wire f
private abbrev J (n : ℕ) := (A I f).componentsPred n+1
private abbrev s (n : ℕ) := (A I f).repetitionsPred n+1
abbrev Local (n : ℕ) := Fin (J I f n) → Fin (s I f n) → Bits (d n) → PMF (Option (Bits n))

def pooled (read : (n : ℕ) → Local I f n) : InverterLaw d := fun n y =>
  paddedTrial none fun i => paddedTrial none fun j => read n i j y

theorem mass (read : (n : ℕ) → Local I f n) (n : ℕ) :
    ∑ i, ∑ j, (experiment (f n) (read n i j) true).toReal =
      ((V19OrderedPublic.publicCount I f n : ℝ) * V19OrderedPublic.repetitionCount I f n) *
        (inversionProbability f (pooled I f read) n).toReal := by
  let g := fun i j => experiment (f n) (read n i j)
  change _ = _ * (experiment (f n) (pooled I f read n) true).toReal
  unfold pooled
  rw [padded_experiment]
  simp_rw [padded_experiment]
  calc
    _ = ∑ i, (padded (s I f n) : ℝ) * (paddedTrial false (g i) true).toReal :=
      Finset.sum_congr rfl fun i _ => paddedTrial_mass false true (by decide) (g i)
    _ = _ := by
      rw [← Finset.mul_sum,paddedTrial_mass false true (by decide) (fun i => paddedTrial false (g i))]
      ring

/-- Jensen's inequality with the omitted abort positions included as zero.
The repetition factor appears because the public forced sum divides only
by the padded component count. -/
theorem lower (read : (n : ℕ) → Local I f n) (n : ℕ) (pair : Fin (J I f n) → Fin (s I f n) → ℝ)
    (D loss : ℝ) (pos : 0 < D) (nonneg : 0 ≤ loss)
    (chv : ∀ i j, pair i j ^ 2 / D - loss ≤ (experiment (f n) (read n i j) true).toReal) :
    (V19OrderedPublic.forcedAverage I f n pair / (V19OrderedPublic.repetitionCount I f n : ℝ))^2 / D - loss ≤
      (inversionProbability f (pooled I f read) n).toReal := by
  let g : ℝ := V19OrderedPublic.publicCount I f n
  let r : ℝ := V19OrderedPublic.repetitionCount I f n
  let m : ℝ := g*r
  let X := Fin (J I f n) × Fin (s I f n)
  let p : X → ℝ := fun z => pair z.1 z.2
  let q : X → ℝ := fun z => (experiment (f n) (read n z.1 z.2) true).toReal
  have gp : 0 < g := by dsimp [g,V19OrderedPublic.publicCount,padded]; positivity
  have rp : 0 < r := by dsimp [r,V19OrderedPublic.repetitionCount,padded]; positivity
  have mp : 0 < m := mul_pos gp rp
  have count : (Fintype.card X : ℝ) ≤ m := by
    change (Fintype.card (Fin (J I f n) × Fin (s I f n)) : ℝ) ≤ _
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    dsimp only [m,g,r,V19OrderedPublic.publicCount,V19OrderedPublic.repetitionCount]
    exact_mod_cast Nat.mul_le_mul (le_padded (J I f n)) (le_padded (s I f n))
  have squares : (∑ z, p z)^2 ≤ m * ∑ z, (p z)^2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := p)
    exact h.trans (mul_le_mul_of_nonneg_right (by simpa using count) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have localBound : ∑ z, p z^2 ≤ D * ((∑ z, q z) + m*loss) := by
    have total := Finset.sum_le_sum (s := (Finset.univ : Finset X)) (fun (z : X) _ =>
      (div_le_iff₀ pos).mp (sub_le_iff_le_add.mp (chv z.1 z.2)))
    simp only [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
    have padding := mul_le_mul_of_nonneg_right count nonneg
    change ∑ z, p z^2 ≤ _ at total
    dsimp only [q]
    nlinarith [mul_le_mul_of_nonneg_right padding pos.le]
  have game : (∑ z, q z) = m * (inversionProbability f (pooled I f read) n).toReal := by
    rw [Fintype.sum_prod_type]; exact mass I f read n
  have mean : V19OrderedPublic.forcedAverage I f n pair / r = (∑ z, p z) / m := by
    rw [Fintype.sum_prod_type]
    exact div_div .. 
  rw [mean,div_pow,div_div]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos mp) pos)).mpr
  have h := squares.trans (mul_le_mul_of_nonneg_left localBound mp.le)
  rw [game] at h
  linarith only [h]

end
end OwfCommit.V19HeavyPooledInversion

