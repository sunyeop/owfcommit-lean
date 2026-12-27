import OwfCommit.Simulation.Implementation.SimulatorBackend

/-! Matrix rules for the basis permutations and phases of the reversible
simulator circuit. The private index is an untouched spectator. -/
namespace OwfCommit.SZKPhaseColumns

open ClassicalInteraction Matrix SimulatorCost
open scoped Classical
noncomputable section

abbrev WireState (d m : ℕ) := Fin d × (Fin m → Bool)

def coordinate (d m : ℕ) : WireState d m ≃ Fin (d * 2^m) :=
  (Equiv.prodCongr (Equiv.refl _) (PermutationDecoder.binary m)).trans finProdFinEquiv

def column {w : ℕ} (f : Fin w → Fin w) (phase : Fin w → ℂ) : Operator w :=
  fun i j => if i = f j then phase j else 0

theorem column_diagonal {w : ℕ} (phase : Fin w → ℂ) :
    column id phase = Matrix.diagonal phase := by
  ext i j : 1
  by_cases h : i = j <;> simp [column, h]

theorem column_one {w : ℕ} : column (w := w) id (fun _ => 1) = 1 := by
  rw [column_diagonal]
  exact Matrix.diagonal_one

theorem column_mul {w : ℕ} (f g : Fin w → Fin w) (a b : Fin w → ℂ) :
    column g b * column f a = column (g ∘ f) (fun j => b (f j) * a j) := by
  ext i j : 1
  simp [Matrix.mul_apply, column, mul_ite]

theorem column_adjoint {w : ℕ} (f : Equiv.Perm (Fin w)) (a : Fin w → ℂ) :
    (column f a)ᴴ = column f.symm (fun j => star (a (f.symm j))) := by
  ext i j : 1
  simp only [Matrix.conjTranspose_apply, column, apply_ite star, star_zero]
  by_cases h : i = f.symm j
  · subst i
    simp
  · have h' : j ≠ f i := fun h' => h (by rw [h', Equiv.symm_apply_apply])
    simp [h, h']

def columnUnitary {w : ℕ} (f : Equiv.Perm (Fin w)) (a : Fin w → ℂ)
    (unit : ∀ j, a j * star (a j) = 1) : unitaryGroup (Fin w) ℂ :=
  ⟨column f a, Matrix.mem_unitaryGroup_iff.mpr (by
    change column f a * (column f a)ᴴ = 1
    rw [column_adjoint, column_mul, ← column_one]
    have comp : (f : Fin w → Fin w) ∘ f.symm = id := funext f.apply_symm_apply
    rw [comp]
    congr 1
    ext j
    rw [unit])⟩

/-- A column in the addressed bit coordinates, with arbitrary private dimension. -/
def wired {d m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool)) (a : (Fin m → Bool) → ℂ) :
    Operator (d * 2^m) :=
  let E := coordinate d m
  column (fun j => E ((E.symm j).1, f (E.symm j).2)) (fun j => a (E.symm j).2)

theorem wired_entry {d m : ℕ} (f : (Fin m → Bool) → (Fin m → Bool))
    (a : (Fin m → Bool) → ℂ) (i j : WireState d m) :
    wired f a (coordinate d m i) (coordinate d m j) =
      if i = (j.1, f j.2) then a j.2 else 0 := by
  simp [wired, column]

theorem wired_one {d m : ℕ} : wired (d := d) (m := m) id (fun _ => 1) = 1 := by
  rw [← column_one]
  simp [wired]
  rfl

theorem wired_mul {d m : ℕ} (f g : (Fin m → Bool) → (Fin m → Bool))
    (a b : (Fin m → Bool) → ℂ) :
    wired (d := d) g b * wired f a = wired (g ∘ f) (fun x => b (f x) * a x) := by
  simp [wired, column_mul, Function.comp_def]

def wiredUnitary {d m : ℕ} (f : Equiv.Perm (Fin m → Bool)) (a : (Fin m → Bool) → ℂ)
    (unit : ∀ x, a x * star (a x) = 1) : unitaryGroup (Fin (d * 2^m)) ℂ :=
  columnUnitary ((coordinate d m).permCongr (Equiv.prodCongr (Equiv.refl _) f))
    (fun j => a ((coordinate d m).symm j).2) (fun _ => unit _)

theorem wiredUnitary_val {d m : ℕ} (f : Equiv.Perm (Fin m → Bool))
    (a : (Fin m → Bool) → ℂ) (unit : ∀ x, a x * star (a x) = 1) :
    (wiredUnitary (d := d) f a unit).val = wired f a := rfl

theorem wiredUnitary_adjoint {d m : ℕ} (f : Equiv.Perm (Fin m → Bool))
    (a : (Fin m → Bool) → ℂ) (unit : ∀ x, a x * star (a x) = 1) :
    (wiredUnitary (d := d) f a unit).valᴴ = wired f.symm (fun x => star (a (f.symm x))) := by
  change (column ((coordinate d m).permCongr (Equiv.prodCongr (Equiv.refl _) f))
    (fun j => a ((coordinate d m).symm j).2))ᴴ = _
  rw [column_adjoint]
  let E := coordinate d m
  let p := E.permCongr (Equiv.prodCongr (Equiv.refl _) f)
  have inv (j : Fin (d * 2^m)) : p.symm j = E ((E.symm j).1, f.symm (E.symm j).2) := by
    apply p.injective
    simp [p, Equiv.permCongr_apply]
  change column p.symm (fun j => star (a (E.symm (p.symm j)).2)) =
    column (fun j => E ((E.symm j).1, f.symm (E.symm j).2))
      (fun j => star (a (f.symm (E.symm j).2)))
  ext i j : 1
  simp [column, inv]

end
end OwfCommit.SZKPhaseColumns
