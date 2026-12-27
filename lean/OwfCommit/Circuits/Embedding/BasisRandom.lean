import OwfCommit.Circuits.Embedding.BasisBorn
import OwfCommit.Circuits.Embedding.BasisHadamard
import OwfCommit.Circuits.MeasuredPrograms.Born

/-!
# Coherent generation of a classical fair tape

The circuit retains the tape label in its input register. This makes the
branches disjoint at the final measurement. We first identify the law on
all output wires and then discard the suffix.
-/
namespace OwfCommit.CircuitBasis

open Matrix SimulatorCost
open VerifierInputWalk (Steps)
open FiniteGateSet (invSqrtTwo)
open UniformInverter (zeroBasis Readout)
open FairTapeMachine (append)
open ProverResponseLaw (insert)
open scoped ENNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem tape_coord {q m c a : ℕ} (x : Bits m) (z y : Bits c) (i j : Fin (2^q)) :
    input q a (append x z) i = input q a (append x y) j ↔ z = y ∧ i = j := by
  constructor
  · intro eq
    simp only [input,Function.Embedding.coeFn_mk,Equiv.apply_eq_iff_eq,Prod.mk.injEq] at eq
    refine ⟨funext fun k => ?_,eq.1⟩
    have bit := congrFun eq.2 (Fin.castAdd a (Fin.natAdd m k))
    simpa only [append,Fin.append_left,Fin.append_right] using bit
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem tape_mass {c : ℕ} (z : Bits c) (u : ℂ) :
    ENNReal.ofReal (‖invSqrtTwo ^ c * u‖ ^ 2) =
      PMF.uniformOfFintype (Bits c) z * ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [MeasuredProgramBorn.amplitude_sq,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity),PMF.uniformOfFintype_apply]
  simp [Bits,ENNReal.ofReal_pow]

variable {q m c a : ℕ} (x : Bits m) (W : Steps (q+((m+c)+a))) (w : Bits c → Steps q)
    (h : ∀ z, run W * insert (input q a (append x z)) =
      insert (input q a (append x z)) * run (w z))
include h

private theorem tape_column (j : Fin (2^(q+((m+c)+a)))) :
    run (hadamards q m c a ++ W) j (input q a (append x (fun _ : Fin c => false)) (zeroBasis q)) =
      ∑ z : Bits c, invSqrtTwo ^ c * ∑ i : Fin (2^q),
        if j = input q a (append x z) i then run (w z) i (zeroBasis q) else 0 := by
  have action := hadamards_continue q c a x W
  simp_rw [h] at action
  have col := congrFun (congrFun action j) (zeroBasis q)
  simpa only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,ProverResponseLaw.insert,
    mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] using col

/-- Exact joint law of the classical tape, the quantum output, and all
other wires. This includes tapes of length zero. -/
theorem randomized_joint :
    born q a (append x (fun _ : Fin c => false)) (hadamards q m c a ++ W) =
      (PMF.uniformOfFintype (Bits c)).bind (fun z =>
        (UniformInverter.born (w z)).map (input q a (append x z))) := by
  ext j
  rw [born_apply,tape_column x W w h]
  simp only [PMF.bind_apply,PMF.map_apply,tsum_fintype]
  by_cases inside : ∃ z : Bits c, ∃ i, j = input q a (append x z) i
  · obtain ⟨z,i,rfl⟩ := inside
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp only [(input q a (append x z)).injective.eq_iff,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true]
      rw [tape_mass z,UniformInverter.born_apply]
    · intro y _ ne
      simp [tape_coord,Ne.symm ne]
    · intro y _ ne
      simp [tape_coord,Ne.symm ne]
  · have outside (z : Bits c) (i) : j ≠ input q a (append x z) i :=
      fun eq => inside ⟨z,i,eq⟩
    simp [outside]

/-- After discarding the suffix, the coherent execution has exactly
the output law of the original circuit chosen using a fair tape. -/
theorem randomized :
    (born q a (append x (fun _ : Fin c => false)) (hadamards q m c a ++ W)).map
      (front q (m+c) a) =
      (PMF.uniformOfFintype (Bits c)).bind (fun z => UniformInverter.born (w z)) := by
  rw [randomized_joint x W w h,PMF.map_bind]
  have project (z : Bits c) : front q (m+c) a ∘ input q a (append x z) = id :=
    funext (front_input q a (append x z))
  simp only [PMF.map_comp,project,PMF.map_id]

theorem randomized_read (R : Readout) (n : ℕ) (ok : R.Fits n q) :
    (born q a (append x (fun _ : Fin c => false)) (hadamards q m c a ++ W)).map
      (R.read n (q+((m+c)+a))) =
      (PMF.uniformOfFintype (Bits c)).bind (fun z =>
        (UniformInverter.born (w z)).map (R.read n q)) := by
  rw [read_front R n q (m+c) a ok,← PMF.map_comp,randomized x W w h,PMF.map_bind]

end
end OwfCommit.CircuitBasis
