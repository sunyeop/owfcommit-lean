import OwfCommit.Circuits.Control.Defer

/-!
# Measuring the original adaptive computation on the all-zero state

Each step immediately projects the quantum data or updates the classical
history. The final Born measurement is on the data wires only. Histories
with probability zero are retained and no success conditioning is used.
-/
namespace OwfCommit.CircuitAdaptiveInverter

open Matrix CircuitDefer
open UniformInverter (Readout zeroState zeroBasis)
open CircuitGates (Circuit)
open AdaptiveInstructionLayer (sector)
open FiniteGateSet (basis)
open RewindCircuit (extend extend_mul extend_adjoint)
open scoped Classical ENNReal

noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {q s : ℕ}

/-- Every data qubit starts at zero and all classical bits are unset. -/
def initial (q s : ℕ) (h : Bits s) : Operator (2^q) :=
  if h = blank s then (zeroState q).density else 0

def propagate (σ : Bits s → Operator (2^q)) (a : Op q s) (h : Bits s) :
    Operator (2^q) :=
  a.kraus h * σ (a.previous h) * (a.kraus h)ᴴ

/-- Unnormalized density for a particular history, before the terminal
data measurement. This definition only uses the source instructions. -/
def branch (A : Program q s) : Bits s → Operator (2^q) :=
  A.foldl propagate (initial q s)

private theorem fold (A : Program q s) (K : Columns q s) (ρ : Operator (2^q)) :
    A.foldl propagate (fun h => K h * ρ * (K h)ᴴ) =
      fun h => A.foldl advance K h * ρ * (A.foldl advance K h)ᴴ := by
  induction A generalizing K with
  | nil => rfl
  | cons a A ih =>
    have eq : propagate (fun h => K h * ρ * (K h)ᴴ) a =
        fun h => advance K a h * ρ * (advance K a h)ᴴ := by
      funext h
      simp only [propagate,advance,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [List.foldl_cons,List.foldl_cons,eq,ih]

theorem branch_path (A : Program q s) (h : Bits s) :
    branch A h = path A h * (zeroState q).density * (path A h)ᴴ := by
  have start_eq : initial q s =
      fun p => start q s p * (zeroState q).density * (start q s p)ᴴ := by
    funext p
    by_cases e : p = blank s <;> simp [e,initial,start]
  rw [branch,start_eq,fold]
  rfl

/-- The one-dimensional reference recovers the original adaptive
unmeasured data state inside the deferred physical computation. -/
theorem deferred_result (A : Program q s) (valid : Valid A) (t : ℕ)
    (time : 66 * cost A ≤ t) (h : Bits s) :
    block q h h 1 (deferred A t 1 (extend 1 (zeroState q).density)) =
      extend 1 (branch A h) := by
  rw [deferral A valid t time,measured_path,evolve,branch_path]
  simp only [extend_mul,extend_adjoint]

theorem branch_total (A : Program q s) (valid : Valid A) :
    (∑ h, (branch A h).trace) = 1 := by
  calc
    _ = ∑ h, ((path A h)ᴴ * path A h * (zeroState q).density).trace := by
      apply Finset.sum_congr rfl
      intro h _
      rw [branch_path]
      exact Matrix.trace_mul_cycle _ _ _
    _ = 1 := by
      rw [← Matrix.trace_sum,← Finset.sum_mul,complete A valid,Matrix.one_mul,
        (zeroState q).normalized]

theorem diagonal (A : Program q s) (h : Bits s) (i : Fin (2^q)) :
    (branch A h i i).re = ‖path A h i (zeroBasis q)‖ ^ 2 := by
  rw [branch_path,Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (zeroBasis q) (Finset.mem_univ _)]
  · simp [zeroState,Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  · intro a _ ha
    simp [zeroState,Matrix.mul_diagonal,ha]

/-- Joint history and final data distribution on the original device. -/
def outcomes (A : Program q s) (valid : Valid A) : PMF (Bits s × Fin (2^q)) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (branch A o.1 o.2 o.2).re) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => by rw [diagonal]; positivity),
      Fintype.sum_prod_type]
    have total := congrArg Complex.re (branch_total A valid)
    simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] at total
    rw [total,ENNReal.ofReal_one])

theorem outcomes_apply (A : Program q s) (valid : Valid A) (h : Bits s) (i : Fin (2^q)) :
    outcomes A valid (h,i) = ENNReal.ofReal (‖path A h i (zeroBasis q)‖ ^ 2) := by
  rw [outcomes,PMF.ofFintype_apply,diagonal]

def observe (A : Program q s) (valid : Valid A) (R : Readout) (n : ℕ) :
    PMF (Option (Bits n)) :=
  (outcomes A valid).map (fun o => R.read n q o.2)

theorem reject (A : Program q s) (valid : Valid A) (R : Readout) (n : ℕ)
    (bad : ¬ R.Fits n q) : observe A valid R n = PMF.pure none := by
  have eq : R.read n q = fun _ => none := by
    funext i
    simp only [Readout.read,dite_eq_right bad]
  rw [observe,eq]
  exact PMF.map_const _ _

/-- The last two work wires have no support outside the clean sector. -/
def position (o : Bits s × Fin (2^q)) : Fin (2^(q+s+2)) := sector q o.1 o.2

theorem position_injective (q s : ℕ) : Function.Injective (position (q := q) (s := s)) := by
  rintro ⟨h,i⟩ ⟨p,j⟩ e
  have pair := sector_pair h p i j e
  exact Prod.ext pair.1 pair.2

theorem sector_zero (q s : ℕ) :
    sector q (blank s) (zeroBasis q) = zeroBasis (q+s+2) := by
  have col := sector_cast (blank s) (zeroBasis q)
  rw [record_blank,CircuitBorn.zero_index] at col
  rw [CircuitBorn.zero_index,CircuitBorn.zero_index]
  apply Fin.ext
  exact (congrArg Fin.val col).trans (by simp)

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

private theorem outside (A : Program q s) (valid : Valid A) (j : Fin (2^(q+s+2)))
    (bad : j ∉ Set.range (position (q := q) (s := s))) :
    SimulatorCost.run (compile A) j (zeroBasis (q+s+2)) = 0 := by
  rw [← sector_zero,← OwfCommit.NativeResponseSectors.multiply_insert
    (SimulatorCost.run (compile A)) (sector q (blank s)) j (zeroBasis q)]
  change (SimulatorCost.run (compile A) * E q (blank s)) j (zeroBasis q) = 0
  rw [compiled_columns A valid,bundle,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro h _
  apply OwfCommit.NativeResponseSectors.insert_mul_outside
  rintro ⟨i,e⟩
  exact bad ⟨(h,i),e⟩

/-- Equality before hiding the entire history. This controls correlations
between every intermediate bit and every final data bit. -/
theorem joint (A : Program q s) (valid : Valid A) (t : ℕ) (time : 66 * cost A ≤ t) :
    CircuitBorn.born (circuit A t) = (outcomes A valid).map position := by
  ext j
  rw [CircuitBorn.born_apply,circuit_matrix A t time,PMF.map_apply]
  by_cases hit : j ∈ Set.range (position (q := q) (s := s))
  · obtain ⟨⟨h,i⟩,rfl⟩ := hit
    rw [tsum_eq_single (h,i)]
    · rw [ite_eq_left rfl,outcomes_apply,← sector_zero,position,path_entry A valid]
    · intro k ne
      exact ite_eq_right (fun e => ne ((position_injective q s) e).symm)
  · have miss (o : Bits s × Fin (2^q)) : j ≠ position o := fun e => hit ⟨o,e.symm⟩
    rw [outside A valid j hit]
    simp [miss]

theorem read_history (R : Readout) (n : ℕ) (ok : R.Fits n q)
    (h : Bits s) (i : Fin (2^q)) :
    R.read n (q+s+2) (sector q h i) = R.read n q i := by
  have le : q ≤ q+s+2 := by omega
  have fits : R.Fits n (q+s+2) := ⟨lt_of_lt_of_le ok.1 le,ok.2.1.trans le,ok.2.2⟩
  obtain ⟨x,rfl⟩ := (basis q).surjective i
  rw [sector_basis,R.read_basis fits,R.read_basis ok]
  have front (j : Fin q) :
      OpeningNativeControl.bits false (Fin.append x h) (live s j) = x j := by
    rw [live,OpeningNativeControl.bits_data,Fin.append_left]
  have flag := front ⟨R.flag,ok.1⟩
  have out (a : Fin n) := front ⟨R.first+a.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left a.isLt _) ok.2.1⟩
  simp only [live,OpeningNativeControl.dataWire,Fin.castAdd,Fin.castLE] at flag out
  rw [flag,funext out]

theorem observe_deferred (A : Program q s) (valid : Valid A) (t : ℕ)
    (time : 66 * cost A ≤ t) (R : Readout) (n : ℕ) (ok : R.Fits n q) :
    (CircuitBorn.born (circuit A t)).map (R.read n (q+s+2)) =
      observe A valid R n := by
  rw [joint A valid t time,PMF.map_comp,observe]
  exact congrArg (fun f => (outcomes A valid).map f)
    (funext fun o => read_history R n ok o.1 o.2)

/-- A fixed circuit is a single unconditional word with no record. -/
def bare (C : Circuit q) : Program q 0 := [.gates none C.word]

theorem bare_valid (C : Circuit q) : Valid (bare C) := by
  simp [Valid,bare,Op.destination]

theorem bare_data (C : Circuit q) :
    (outcomes (bare C) (bare_valid C)).map Prod.snd = CircuitBorn.born C := by
  ext i
  rw [PMF.map_apply,tsum_eq_single (blank 0,i)]
  · rw [ite_eq_left rfl,outcomes_apply,CircuitBorn.born_apply,← C.exact_run]
    simp [path,bare,advance,Op.kraus,enabled,Op.previous,start]
  · rintro ⟨p,j⟩ ne
    exact ite_eq_right (fun h => ne (Prod.ext (Subsingleton.elim p (blank 0)) h.symm))

theorem observe_bare (C : Circuit q) (R : Readout) (n : ℕ) :
    observe (bare C) (bare_valid C) R n =
      (CircuitBorn.born C).map (R.read n q) := by
  rw [← bare_data C,PMF.map_comp]
  rfl

end
end OwfCommit.CircuitAdaptiveInverter
