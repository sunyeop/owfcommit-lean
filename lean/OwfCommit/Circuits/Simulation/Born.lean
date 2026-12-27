import OwfCommit.Circuits.GateLists.Gates
import OwfCommit.Extraction.CHV.StartupWirePadding
import OwfCommit.Simulation.Implementation.PhaseLayout

/-!
# Measurement after padding a fixed-wiring circuit

The law uses the product of the enabled matrices, the all-zero density
matrix and a computational basis measurement. Widening the register adds
only zero outcomes to its low-order suffix. Both the success flag and
the full candidate field are therefore unchanged whenever the original
readout fits. An originally malformed readout must still be rejected.
-/
namespace OwfCommit.CircuitBorn

open Matrix CircuitGates CHVStartupWirePadding FiniteGateSet
open UniformInverter (PhysicalStep Readout zeroBasis zeroState unitaryChannel)
open scoped ENNReal

open private OwfCommit.SZKPhaseLayout.binary_zero from OwfCommit.Simulation.Implementation.PhaseLayout

variable {q Q : ℕ}

theorem zero_index (q : ℕ) : zeroBasis q = 0 := by
  change (NPFastBinary.binary q) (fun _ => false) = 0
  rw [NPFastBinary.binary_eq]
  exact OwfCommit.SZKPhaseLayout.binary_zero q

/-- Wires in the original word keep their physical addresses. -/
def widen (w : List (PhysicalStep q)) (fit : q ≤ Q) : List (PhysicalStep Q) :=
  (Nat.add_sub_of_le fit : q + (Q - q) = Q) ▸ padWord (Q - q) w

theorem widen_add (w : List (PhysicalStep q)) (s : ℕ) :
    widen w (Nat.le_add_right q s) = padWord s w := by
  have unique (a : ℕ) (h : q+a = q+s) :
      (h ▸ padWord a w : List (PhysicalStep (q+s))) = padWord s w := by
    obtain rfl := Nat.add_left_cancel h
    rfl
  exact unique _ (Nat.add_sub_of_le (Nat.le_add_right q s))

/-- Embed a basis label by adjoining untouched zero bits. -/
def embed (fit : q ≤ Q) (i : Fin (2^q)) : Fin (2^Q) :=
  Fin.cast (congrArg (fun a : ℕ => 2^a) (Nat.add_sub_of_le fit))
    (pairBasis q (Q-q) (i,0))

theorem embed_add (q s : ℕ) (i : Fin (2^q)) :
    embed (Nat.le_add_right q s) i = pairBasis q s (i,0) := by
  have unique (a : ℕ) (h : q+a = q+s) :
      Fin.cast (congrArg (fun n : ℕ => 2^n) h) (pairBasis q a (i,0)) = pairBasis q s (i,0) := by
    obtain rfl := Nat.add_left_cancel h
    rfl
  exact unique _ (Nat.add_sub_of_le (Nat.le_add_right q s))

theorem embed_injective (fit : q ≤ Q) : Function.Injective (embed fit) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le fit
  intro i j h
  rw [embed_add,embed_add] at h
  exact congrArg Prod.fst ((pairBasis q s).injective h)

@[simp] theorem widen_length (w : List (PhysicalStep q)) (fit : q ≤ Q) :
    (widen w fit).length = w.length := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [widen_add,padWord_length]

@[simp] theorem widen_raw (w : List (PhysicalStep q)) (fit : q ≤ Q) :
    (widen w fit).map GateStream.rawStep = w.map GateStream.rawStep := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [widen_add]
  simp only [padWord,List.map_map,Function.comp_def,padStep_raw]

noncomputable section

def born (C : Circuit q) : PMF (Fin (2^q)) :=
  SourceStopExecution.Quantum.basis
    (InverterGateError.evolve (unitaryChannel C.matrix C.gram) (zeroState q))

theorem born_apply (C : Circuit q) (j : Fin (2^q)) :
    born C j = ENNReal.ofReal (‖C.matrix j (zeroBasis q)‖ ^ 2) := by
  rw [born,SourceStopExecution.Quantum.basis_apply]
  change ENNReal.ofReal (((unitaryChannel C.matrix C.gram).apply
    (zeroState q).density) j j).re = _
  rw [UniformInverter.unitaryChannel_apply,Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (zeroBasis q) (Finset.mem_univ _)]
  · simp [zeroState,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,ENNReal.ofReal_pow,norm_nonneg]
    rw [← Complex.ofReal_pow,Complex.ofReal_re,ENNReal.ofReal_pow (norm_nonneg _)]
    rw [ofReal_norm]
  · intro a _ ha
    simp [zeroState,Matrix.mul_diagonal,ha]

theorem born_word (C : Circuit q) : born C = UniformInverter.born C.word := by
  ext j
  rw [born_apply,UniformInverter.born_apply,C.exact_run]

theorem born_place (w : List (PhysicalStep q)) (t : ℕ) (h : w.length ≤ t) :
    born (place t w) = UniformInverter.born w := by
  rw [born_word,place_word t w h]

/-- A completely disabled circuit deterministically leaves the flag clear.
This also covers zero width and a readout outside the padded register. -/
theorem read_empty (R : Readout) (n Q t : ℕ) :
    (born (place t ([] : List (PhysicalStep Q)))).map (R.read n Q) = PMF.pure none := by
  have blank : UniformInverter.born ([] : List (PhysicalStep Q)) = PMF.pure (zeroBasis Q) := by
    ext i
    rw [UniformInverter.born_apply,PMF.pure_apply]
    by_cases hi : i = zeroBasis Q <;> simp [SimulatorCost.run,Matrix.one_apply,hi]
  have reject : R.read n Q (zeroBasis Q) = none := by
    by_cases fit : R.Fits n Q
    · rw [zeroBasis,R.read_basis fit]
      rfl
    · simp [Readout.read,fit]
  rw [born_place _ _ (Nat.zero_le _),blank,PMF.pure_map,reject]

/-- Joint distribution on active and spectator bits, including all
outcomes whose spectator coordinate has Born weight zero. -/
theorem born_pad (w : List (PhysicalStep q)) (s t : ℕ) (h : w.length ≤ t) :
    born (place t (padWord s w)) =
      (UniformInverter.born w).map (fun i => pairBasis q s (i,0)) := by
  ext j
  obtain ⟨⟨i,u⟩,rfl⟩ := (pairBasis q s).surjective j
  rw [born_apply,place_matrix _ _ (by simpa only [padWord_length] using h),
    initialized_column,zero_index s,PMF.map_apply,tsum_fintype,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · by_cases hu : u = 0
    · subst u
      rw [ite_eq_left rfl,ite_eq_left rfl,UniformInverter.born_apply]
    · rw [ite_eq_right hu,ite_eq_right (fun a => hu (congrArg Prod.snd ((pairBasis q s).injective a)))]
      simp
  · intro k _ ne
    exact ite_eq_right (fun a => ne.symm (congrArg Prod.fst ((pairBasis q s).injective a)))

theorem born_widen (w : List (PhysicalStep q)) (fit : q ≤ Q) (t : ℕ) (h : w.length ≤ t) :
    born (place t (widen w fit)) = (UniformInverter.born w).map (embed fit) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [widen_add,born_pad w s t h,funext (embed_add q s)]

theorem read_pad (R : Readout) (n q s : ℕ) (ok : R.Fits n q) (i : Fin (2^q)) :
    R.read n (q+s) (pairBasis q s (i,0)) = R.read n q i := by
  have fits : R.Fits n (q+s) :=
    ⟨Nat.lt_of_lt_of_le ok.1 (Nat.le_add_right _ _),ok.2.1.trans (Nat.le_add_right _ _),ok.2.2⟩
  have front (j : Fin q) :
      (basis (q+s)).symm (pairBasis q s (i,0)) (Fin.castAdd s j) = (basis q).symm i j := by
    rw [pairBasis_apply,Equiv.symm_apply_apply,Fin.append_left]
  have flag := front ⟨R.flag,ok.1⟩
  have out (a : Fin n) := front ⟨R.first + a.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) ok.2.1⟩
  simp only [Readout.read,dite_eq_left ok,dite_eq_left fits]
  simp only [Fin.castAdd,Fin.castLE] at flag out
  rw [flag,funext out]

theorem read_embed (R : Readout) (n : ℕ) (fit : q ≤ Q) (ok : R.Fits n q) (i : Fin (2^q)) :
    R.read n Q (embed fit i) = R.read n q i := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le fit
  rw [embed_add,read_pad R n q s ok]

/-- Width and sweep budget may be selected independently of the input
and coins. The value on the right is exactly the original readout law. -/
theorem read_widen (w : List (PhysicalStep q)) (fit : q ≤ Q) (t : ℕ) (h : w.length ≤ t)
    (R : Readout) (n : ℕ) (ok : R.Fits n q) :
    (born (place t (widen w fit))).map (R.read n Q) =
      (UniformInverter.born w).map (R.read n q) := by
  rw [born_widen w fit t h,PMF.map_comp]
  exact congrArg (PMF.map · (UniformInverter.born w)) (funext (read_embed R n fit ok))

end
end OwfCommit.CircuitBorn
