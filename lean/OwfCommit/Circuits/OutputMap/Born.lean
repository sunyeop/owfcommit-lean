import OwfCommit.Circuits.Wiring.Insert
import OwfCommit.OneWayness.Normalization.Basis
import OwfCommit.OneWayness.InverterBornCode

/-! Pushing a deterministic reversible output transformation through the final
measurement of a physical sampler. The original sample is retained in the
unmeasured part of the register, so the new columns are still orthogonal. -/
namespace OwfCommit.SamplerOutputBorn

open Matrix FiniteGateSet SimulatorCost UniformInverter
open CircuitWiring (rename)
open CircuitWiringInsert (insert run_insert)
open NormalizationBasis (blank switches column)
open scoped Classical ENNReal
noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.SourceInstrument.map_apply_injective from OwfCommit.Extraction.SourceInstrument

variable {q p : ℕ} (e : Fin q ↪ Fin p) (F G : Bits q → Bits p)
    (inside : ∀ x, F x ∘ e = x)
    (outside : ∀ x y i, i ∉ Set.range e → F x i = F y i)
    (remain : ∀ x, G x ∘ e = x)
    (W : List (PhysicalStep q)) (D : List (PhysicalStep p))
    (act : ∀ x y, run D (basis p y) (basis p (F x)) =
      if y = G x then 1 else 0)

def prepare (z : Bits p) := switches z (List.finRange p)

theorem prepares (z : Bits p) (j : Fin (2^p)) :
    run (prepare z) j (zeroBasis p) = if j = basis p z then 1 else 0 := by
  have h : zeroBasis p = basis p (blank z (List.finRange p)) := by
    apply congrArg (basis p)
    funext i
    simp [blank]
  rw [h]
  exact column _ _ (List.nodup_finRange _) _

include outside act in
theorem assembled :
    run (rename e W ++ D) * ProverResponseLaw.insert (insert e F inside) =
      ProverResponseLaw.insert (insert e G remain) * run W := by
  have moved : run D * ProverResponseLaw.insert (insert e F inside) =
      ProverResponseLaw.insert (insert e G remain) := by
    ext i j : 1
    obtain ⟨a,rfl⟩ := (basis p).surjective i
    obtain ⟨x,rfl⟩ := (basis q).surjective j
    rw [OwfCommit.NativeResponseSectors.multiply_insert,CircuitWiringInsert.insert_basis,act]
    simp [ProverResponseLaw.insert,(basis p).injective.eq_iff]
  rw [run_append, Matrix.mul_assoc,run_insert e F inside outside,← Matrix.mul_assoc,moved]

include inside outside act in
theorem law :
    born (prepare (F (fun _ => false)) ++ (rename e W ++ D)) =
      (born W).map (insert e G remain) := by
  let h := insert e G remain
  let U := rename e W ++ D
  let z := F (fun _ => false)
  have col (j : Fin (2^p)) : run (prepare z ++ U) j (zeroBasis p) =
      (ProverResponseLaw.insert h * run W) j (zeroBasis q) := by
    rw [run_append, Matrix.mul_apply, Finset.sum_eq_single_of_mem (basis p z) (Finset.mem_univ _)]
    · rw [prepares,ite_eq_left rfl,mul_one]
      dsimp only [U,h]
      rw [← assembled e F G inside outside remain W D act,
        OwfCommit.NativeResponseSectors.multiply_insert]
      unfold zeroBasis
      rw [CircuitWiringInsert.insert_basis]
    · intro i _ ne
      rw [prepares,ite_eq_right ne,mul_zero]
  ext j
  rw [born_apply,col]
  by_cases hit : j ∈ Set.range h
  · obtain ⟨i,rfl⟩ := hit
    change _ = (born W).map h (h i)
    rw [OwfCommit.NativeResponseSectors.insert_mul_entry,
      OwfCommit.SourceInstrument.map_apply_injective _ h h.injective,born_apply]
  · rw [OwfCommit.NativeResponseSectors.insert_mul_outside _ _ _ _ hit]
    have ne (i) : j ≠ h i := fun eq => hit ⟨i,eq.symm⟩
    change _ = (born W).map h j
    rw [PMF.map_apply]
    simp [ne]

end
end OwfCommit.SamplerOutputBorn
