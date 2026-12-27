import OwfCommit.Circuits.Ancillas.Base

/-!
# Reading work qubits together with the deferred history

The port groups the fresh work register, the classical history and
two clean scratch wires into one environment. Its zero input column
fixes both the work bits and the history to zero. An arbitrary final
work row and a history yield exactly the corresponding source slice.
-/
namespace OwfCommit.FreshAncilla

open Matrix SimulatorCost
open FiniteGateSet (basis gates)
open CircuitDefer (Program Valid blank compile record record_blank E path_entry
  compiled_columns bundle)
open AdaptiveInstructionLayer (sector)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open CanonicalFlagCoordinates (basis_append_val)

open private OwfCommit.InstrumentDilation.discard_slice from OwfCommit.Quantum.InstrumentDilation
open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2400

variable {q w s : ℕ} (A : Program (q+w) s) (ok : Valid A)

private theorem suffix_address (u : Fin (2^w)) (h : Bits s) :
    (suffix u h).val = u.val * 2^(s+2) + (record h).val := by
  rw [suffix,bits,record,record,basis_append_val,basis_append_val,basis_append_val,
    Equiv.apply_symm_apply,pow_add 2 s 2]
  ring

private theorem blank_suffix (w s : ℕ) : suffix (0 : Fin (2^w)) (blank s) = 0 := by
  apply Fin.ext
  rw [suffix_address,record_blank]
  simp

/-- The data prefix retains its original order when the work qubits
are reclassified as part of the environment. -/
private theorem sector_address (i : Fin (2^q)) (u : Fin (2^w)) (h : Bits s) :
    Fin.cast (volume q w s) (sector (q+w) h (pairBasis q w (i,u))) =
      finProdFinEquiv (i,suffix u h) := by
  have eq := congrArg Fin.val (CircuitDefer.sector_cast h (pairBasis q w (i,u)))
  change (sector (q+w) h (pairBasis q w (i,u))).val =
    (record h).val + 2^(s+2) * (pairBasis q w (i,u)).val at eq
  apply Fin.ext
  change (sector (q+w) h (pairBasis q w (i,u))).val =
    (suffix u h).val + 2^(w+s+2)*i.val
  rw [eq,suffix_address,pairBasis_apply,basis_append_val,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,
    Nat.add_assoc w s 2,pow_add 2 w (s+2)]
  ring

private theorem entry (a : Fin (2^(w+s+2))) (i j : Fin (2^q)) :
    operator A a i j =
      (run (compile A) * E (q+w) (blank s))
        (Fin.cast (volume q w s).symm (finProdFinEquiv (i,a))) (pairBasis q w (j,0)) := by
  rw [operator,MeasuredGateError.kraus,OwfCommit.InstrumentDilation.discard_slice]
  change (run (native A).gates * ProverResponseLaw.insert (native A).blank) _ _ = _
  rw [OwfCommit.NativeResponseSectors.multiply_insert,OwfCommit.NativeResponseSectors.multiply_insert]
  have transport {d e : ℕ} (eq : d = e) (l : List (Step gates d)) (x : Fin e) (y : Fin d) :
      run (eq ▸ l) x (Fin.cast eq y) = run l (Fin.cast eq.symm x) y := by subst e; rfl
  change run (volume q w s ▸ compile A : List (Step gates (2^q * 2^(w+s+2))))
    (finProdFinEquiv (i,a)) (finProdFinEquiv (j,0)) = _
  rw [← blank_suffix w s,← sector_address,transport]

include ok

theorem operator_record (u : Fin (2^w)) (h : Bits s) :
    operator A (suffix u h) = slice A u h := by
  ext i j : 1
  rw [entry,← sector_address,Fin.cast_cast,Fin.cast_refl,
    OwfCommit.NativeResponseSectors.multiply_insert]
  exact path_entry A ok h (pairBasis q w (i,u)) (pairBasis q w (j,0))

/-- All other environment indices have a zero matrix on the whole
retained register, independently of the supplied input state. -/
theorem operator_outside (i : Fin (2^(w+s+2))) (bad : ∀ u h, i ≠ suffix u h) :
    operator A i = 0 := by
  ext a j : 1
  rw [entry,compiled_columns A ok,bundle,Matrix.sum_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro h _
  apply OwfCommit.NativeResponseSectors.insert_mul_outside
  rintro ⟨k,hk⟩
  obtain ⟨⟨x,u⟩,rfl⟩ := (pairBasis q w).surjective k
  have eq := congrArg (Fin.cast (volume q w s)) hk
  rw [sector_address,Fin.cast_cast,Fin.cast_refl] at eq
  exact bad u h (congrArg Prod.snd (finProdFinEquiv.injective eq)).symm

end
end OwfCommit.FreshAncilla
