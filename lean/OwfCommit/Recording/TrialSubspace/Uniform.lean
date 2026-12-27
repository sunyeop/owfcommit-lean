import OwfCommit.Recording.TrialSubspace.Mixed
import OwfCommit.Recording.TrialWires.Copy
import OwfCommit.Arguments.Initialization.Coins

/-! A terminal replacement uses measured sender bits, fresh fair bits
and a controlled choice of single-qubit X gates. Only the initialized
basis embedding is needed to specify the erasure. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open SZKPhaseToggle FiniteGateSet
open CoherentSimulationPad (zeros)
open TrialWireReport (Code state word short reports)
open ProverInitializationCoins (coin)
open private OwfCommit.ProverInitializationCoins.mass from OwfCommit.Arguments.Initialization.Coins
open private OwfCommit.InstrumentComposition.amplitude
  OwfCommit.InstrumentComposition.amplitude_sq from OwfCommit.Quantum.InstrumentComposition

variable {p q k : ℕ}

private def flipBit (i : Fin q) : Toggle (Fin q) := ⟨[],i, by simp, by simp⟩

private theorem flip_bits (l : List (Fin q)) (h : l.Nodup) (x : Bits q) (i : Fin q) :
    execute (l.map flipBit) x i = if i ∈ l then !(x i) else x i := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    change execute (l.map flipBit) ((flipBit j).apply x) _ = _
    rw [ih h.of_cons]
    by_cases e : i = j
    · subst j
      rw [ite_eq_right (List.nodup_cons.mp h).1,ite_eq_left List.mem_cons_self]
      simp [flipBit, Toggle.apply]
    · simp [List.mem_cons, e, flipBit, Toggle.apply, update_other _ _ _ e]

private def writeCode (x y : Bits q) : Code q 0 :=
  ((List.finRange q).filter (fun i => x i != y i)).map flipBit

private theorem write_size (x y : Bits q) : (writeCode x y).length ≤ q := by
  rw [writeCode, List.length_map]
  exact List.length_filter_le _ _ |>.trans (by simp)

private theorem write_effect (x y : Bits q) :
    execute (writeCode x y) (Fin.append x (zeros 0)) = Fin.append y (zeros 0) := by
  have app (x : Bits q) : (Fin.append x (zeros 0) : Bits q) = x := by
    funext i
    exact Fin.append_left x (zeros 0) i
  rw [app, app]
  funext i
  rw [writeCode, flip_bits _ ((List.nodup_finRange q).filter _)]
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy]

def writeRun (i j : Fin (2^q)) (h : q ≤ k) : Run Unit (2^q) k 1 :=
  step (word (writeCode (state i) (state j))) (short _ (Nat.zero_le k) ((write_size _ _).trans h))
    (fun _ => ())

theorem write_entry (i j : Fin (2^q)) (h : q ≤ k) (E : Unit → Operator (2^q)) :
    eval (writeRun i j h).plan 1 [] E i i = E () j j := by
  let a : Fin 1 ↪ Fin (2^q) := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let C := writeCode (state i) (state j)
  have rep : Reports (word C) a (fun _ => j) (fun _ => zeros 0) :=
    reports C a _ _ (fun _ => write_effect (state i) (state j))
  exact (report_entry (word C) (short _ (Nat.zero_le k) ((write_size _ _).trans h))
    (fun _ => ()) a _ _ rep E 0 0).trans (ite_eq_left rfl)

def randomRun (q : ℕ) (hp : p ≤ k) : Run (Fin (2^p)) (2^q) k 1 :=
  step (coin q p) ⟨fun _ => rfl, hp, (ProverInitializationCoins.length q p).trans hp⟩ (basis p)

private theorem normalize (p : ℕ) :
    star (invSqrtTwo^p) * invSqrtTwo^p = ((2^p : ℕ) : ℂ)⁻¹ := by
  rw [← OwfCommit.ProverInitializationCoins.mass p 0,
    OwfCommit.InstrumentComposition.amplitude_sq _ ENNReal.toReal_nonneg]
  simp [PMF.uniformOfFintype_apply]

theorem random_eval (hp : p ≤ k) (E : Fin (2^p) → Operator (2^q)) :
    eval (randomRun q hp).plan 1 [] E =
      ∑ i, ((2^p : ℕ) : ℂ)⁻¹ • E i := by
  change eval (MeasuredProgramLocal.action k (coin q p) (basis p)) 1 [] E = _
  rw [MeasuredProgramLocal.apply _ _ _ hp, ← Equiv.sum_comp (basis p)]
  apply Finset.sum_congr rfl
  intro x _
  rw [show MeasuredProgramLocal.block (coin q p) x =
        invSqrtTwo^p • (1 : Operator (2^q)) from ProverInitializationCoins.amplitude q p _]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [mul_comm, normalize]

def measureAll (h : q ≤ k) : Run (Fin (2^q)) (2^q) k 1 :=
  TrialWireCopy.readRun (Function.Embedding.refl _) (basis q) h

theorem measure_entry (h : q ≤ k) (M : Fin (2^q) → Operator (2^q)) (i j : Fin (2^q)) :
    eval (measureAll h).plan 1 [] M i j = if i = j then M i i j else 0 := by
  let s := Function.Embedding.refl (Fin q)
  let e := Function.Embedding.refl (Fin (2^q))
  have c : Reports (word (TrialWireCopy.copy s)) e e state :=
    reports _ _ _ _ (fun i => TrialWireCopy.copied s (state i))
  have result := report_entry _ (short _ h ((TrialWireCopy.copy_length s).trans_le h))
    (basis q) e e _ c M i j
  simpa [measureAll, TrialWireCopy.readRun, s, e, state, (basis q).symm.apply_eq_iff_eq] using result

def uniformReset (e : Fin (2^p) ↪ Fin (2^q)) (hp : p ≤ k) (hq : q ≤ k) :
    Run Unit (2^q) k 3 :=
  seq (measureAll hq) fun x =>
    seq (randomRun q hp) fun y => writeRun x (e y) hq

theorem uniform_exact (e : Fin (2^p) ↪ Fin (2^q)) (hp : p ≤ k) (hq : q ≤ k) :
    Mixes e (uniformReset e hp hq) := by
  intro E
  ext i j : 1
  unfold uniformReset
  rw [Matrix.submatrix_apply, eval_seq, measure_entry]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, eval_seq, random_eval, Matrix.sum_apply, average_eq]
    simp only [Matrix.smul_apply, write_entry, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Finset.mul_sum]
  · rw [ite_eq_right (fun eq => h (e.injective eq)), Matrix.smul_apply, Matrix.one_apply_ne h,
      smul_zero]

end
end OwfCommit.TrialSubspace
