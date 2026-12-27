import OwfCommit.Circuits.Embedding.BasisLayout

/-!
# Measurement of a circuit with a classical basis input

The full Born distribution is defined on all physical wires before
projecting to the output register. The action on the initialized sector
determines this distribution, including the zero mass outside that sector.
-/
namespace OwfCommit.CircuitBasis

open Matrix SimulatorCost ProverInstruments
open VerifierInputWalk (Steps)
open FiniteGateSet (basis)
open CHVStartupWirePadding (pairBasis pairBasis_apply)
open UniformInverter (Readout zeroBasis runState runState_density)
open scoped ENNReal ComplexOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def basisState {d : ℕ} (i : Fin d) : State d where
  density := Matrix.diagonal fun j => if j = i then 1 else 0
  positive := Matrix.PosSemidef.diagonal (fun j => by split <;> simp)
  normalized := by simp [Matrix.trace_diagonal]

/-- A single gate word acts on data initialized to zero, the classical
input, and clean ancillas. Every physical output wire is measured. -/
def born {m : ℕ} (q a : ℕ) (x : Bits m) (W : Steps (q+(m+a))) :
    PMF (Fin (2^(q+(m+a)))) :=
  SourceStopExecution.Quantum.basis
    (runState W (basisState (input q a x (zeroBasis q))))

theorem born_apply {q m a : ℕ} (x : Bits m) (W : Steps (q+(m+a)))
    (j : Fin (2^(q+(m+a)))) :
    born q a x W j = ENNReal.ofReal (‖run W j (input q a x (zeroBasis q))‖ ^ 2) := by
  rw [born, SourceStopExecution.Quantum.basis_apply, runState_density, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (input q a x (zeroBasis q)) (Finset.mem_univ _)]
  · simp [basisState, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ENNReal.ofReal_pow, norm_nonneg]
    rw [← Complex.ofReal_pow, Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [ofReal_norm]
  · intro k _ hk
    simp [basisState, Matrix.mul_diagonal, hk]

/-- Clean action implies equality of the joint laws before discarding
any part of the input or ancillary registers. -/
theorem born_action {q m a : ℕ} (x : Bits m) (W : Steps (q+(m+a))) (w : Steps q)
    (h : run W * ProverResponseLaw.insert (input q a x) =
      ProverResponseLaw.insert (input q a x) * run w) :
    born q a x W = (UniformInverter.born w).map (input q a x) := by
  ext j
  have col := congrFun (congrFun h j) (zeroBasis q)
  simp only [Matrix.mul_apply, ProverResponseLaw.insert, mul_ite, ite_mul,
    mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at col
  rw [born_apply, col, PMF.map_apply, tsum_fintype]
  by_cases inside : ∃ i, j = input q a x i
  · obtain ⟨i,rfl⟩ := inside
    simp [(input q a x).injective.eq_iff, UniformInverter.born_apply]
  · have outside (i) : j ≠ input q a x i := fun eq => inside ⟨i,eq⟩
    simp [outside]

/-- The first q wires in physical order, for an arbitrary full outcome. -/
def front (q m a : ℕ) (j : Fin (2^(q+(m+a)))) : Fin (2^q) :=
  ((pairBasis q (m+a)).symm j).1

theorem front_input (q a : ℕ) {m : ℕ} (x : Bits m) (i : Fin (2^q)) :
    front q m a (input q a x i) = i := by
  unfold front
  change ((pairBasis q (m+a)).symm (pairBasis q (m+a) (i,_))).1 = i
  rw [Equiv.symm_apply_apply]

/-- The flag and output field ignore the suffix even on outcomes outside
the initialized sector. -/
theorem read_front (R : Readout) (n q m a : ℕ) (ok : R.Fits n q) :
    R.read n (q+(m+a)) = R.read n q ∘ front q m a := by
  funext j
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis q (m+a)).surjective j
  simp only [Function.comp_apply,front,Equiv.symm_apply_apply]
  have fits : R.Fits n (q+(m+a)) :=
    ⟨Nat.lt_of_lt_of_le ok.1 (Nat.le_add_right _ _),ok.2.1.trans (Nat.le_add_right _ _),ok.2.2⟩
  have bit (k : Fin q) :
      (basis (q+(m+a))).symm (pairBasis q (m+a) (i,u)) (Fin.castAdd (m+a) k) =
        (basis q).symm i k := by
    rw [pairBasis_apply,Equiv.symm_apply_apply,Fin.append_left]
  have flag := bit ⟨R.flag,ok.1⟩
  have out (k : Fin n) := bit ⟨R.first + k.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) ok.2.1⟩
  simp only [Readout.read,dite_eq_left ok,dite_eq_left fits]
  simp only [Fin.castAdd,Fin.castLE] at flag out
  rw [flag,funext out]

theorem read_action {q m a : ℕ} (x : Bits m) (W : Steps (q+(m+a))) (w : Steps q)
    (h : run W * ProverResponseLaw.insert (input q a x) =
      ProverResponseLaw.insert (input q a x) * run w)
    (R : Readout) (n : ℕ) (ok : R.Fits n q) :
    (born q a x W).map (R.read n (q+(m+a))) =
      (UniformInverter.born w).map (R.read n q) := by
  rw [born_action x W w h,PMF.map_comp,read_front R n q m a ok]
  exact congrArg (PMF.map · (UniformInverter.born w))
    (funext fun i => congrArg (R.read n q) (front_input q a x i))

end
end OwfCommit.CircuitBasis
