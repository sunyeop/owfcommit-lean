import OwfCommit.Circuits.Simulation.SimulatorViews
import OwfCommit.Simulation.RetainedFields

/-!
# Reading a field of the physical padded register

The simulator's actual output is a qubit register. Extend the padding
isometry by both the separate classical log and the reference. An arbitrary
measurement of a field on the qubit basis is identical on the occupied
subspace to the corresponding field readout of the original register.
-/
namespace OwfCommit.TranscriptBridge
open Matrix OutputChannel CompiledViews RewindCircuit
open CircuitSimulator (padding isometry isometry_apply extended_gram)
open CircuitSimulatorTrace (wires pad)
open RetainedView (record)
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {d m r : ℕ}

private abbrev index (d : ℕ) : Fin d ↪ Fin (2^wires d) :=
  Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two d)

/-- The values assigned to unused padding coordinates never enter the
logical predictor. -/
def restrictField (d : ℕ) (field : Fin (2^wires d) → Fin m) : Fin d → Fin m :=
  field ∘ index d

theorem readout_pad (field : Fin (2^wires d) → Fin m) (c : Fin m) :
    (record field).kraus c * pad d =
      RewindCircuit.extend m (pad d) * (record (restrictField d field)).kraus c := by
  ext z i : 1
  obtain ⟨⟨j,b⟩,rfl⟩ := finProdFinEquiv.surjective z
  let t := index d i
  change (∑ k : Fin (2^wires d), (record field).kraus c (finProdFinEquiv (j,b)) k *
      (if k = t then (1 : ℂ) else 0)) =
    ∑ l : Fin (d*m), RewindCircuit.extend m (pad d) (finProdFinEquiv (j,b)) l *
      (if l = finProdFinEquiv (i,c) ∧ c = field t then (1 : ℂ) else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change (if finProdFinEquiv (j,b) = finProdFinEquiv (t,c) ∧ c = field t
      then (1 : ℂ) else 0) = _
  rw [Finset.sum_eq_single_of_mem (finProdFinEquiv (i,c)) (Finset.mem_univ _)]
  · have h : RewindCircuit.extend m (pad d) (finProdFinEquiv (j,b))
        (finProdFinEquiv (i,c)) = (if j = t then 1 else 0) * (1 : Operator m) b c := by
      rw [RewindCircuit.extend,Matrix.reindex_apply,Matrix.submatrix_apply,
        Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      rfl
    simp only [h,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    by_cases e : j = t <;> by_cases f : b = c <;> simp [e,f,Matrix.one_apply]
  · intro l _ ne
    exact ite_eq_right (fun h => ne h.1)

private def E (d m r : ℕ) := RewindCircuit.extend r (RewindCircuit.extend m (pad d))

private theorem E_gram (d m r : ℕ) : (E d m r)ᴴ * E d m r = 1 := by
  rw [E,← extend_adjoint,← extend_mul,extended_gram,extend_one]

/-- Embed only the private state, leaving the record and reference unchanged. -/
def padLog (d m r : ℕ) : Channel ((d*m)*r) ((2^wires d*m)*r) :=
  isometry (E d m r) (E_gram d m r)

theorem padLog_distance (v : ReceiverViews) {d m r : ℕ}
    (h : v.dim = (d*m)*r) :
    (Channel.mapViews v (h.symm ▸ padLog d m r)).traceDistance = v.traceDistance := by
  cases v with
  | mk dim state positive normalized =>
    dsimp at h
    subst dim
    exact CircuitSimulator.isometry_distance _ _ _

/-- Equality of the actual joint readout, before taking a distance.
No normalization or product-state assumption is imposed. -/
theorem readout_padding (field : Fin (2^wires d) → Fin m) (ρ : Operator (d*r)) :
    (withReference (record field) r).apply ((padding d r).apply ρ) =
      (padLog d m r).apply ((withReference (record (restrictField d field)) r).apply ρ) := by
  let A := RewindCircuit.extend r (pad d)
  let K := (withReference (record field) r).kraus
  let L := (withReference (record (restrictField d field)) r).kraus
  have step (c : Fin m) : K c * A = E d m r * L c := by
    change RewindCircuit.extend r ((record field).kraus c) * RewindCircuit.extend r (pad d) =
      RewindCircuit.extend r (RewindCircuit.extend m (pad d)) *
      RewindCircuit.extend r ((record (restrictField d field)).kraus c)
    rw [← extend_mul, ← extend_mul, readout_pad]
  rw [padding,isometry_apply,padLog,isometry_apply]
  change (∑ c : Fin m, K c * (A * ρ * Aᴴ) * (K c)ᴴ) =
    E d m r * (∑ c : Fin m, L c * ρ * (L c)ᴴ) * (E d m r)ᴴ
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have h := congrArg (fun M => M * ρ * Mᴴ) (step c)
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using h

end
end OwfCommit.TranscriptBridge
