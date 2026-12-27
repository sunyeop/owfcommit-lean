import OwfCommit.Commitment.MainTheorem
import OwfCommit.Hashing.ShiftedTargetHash

/-!
# Native target hash from a fixed-output base hash

The commitment game sees a packed input and a classical output string. The
finite reduction runs on the equivalent block representation and keeps the
stage-one memory label when it converts the random target into a random shift.
-/

namespace OwfCommit.NativeTargetHash

open Filter ShiftedTargetHash
open scoped Classical ENNReal

noncomputable section

/-- A fixed-order packing of blocks, indexed in row-major order. -/
def pack {d m : ℕ} : Blocks d m ≃ Bits (m * d) where
  toFun x i := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv x := by funext i j; simp
  right_inv x := by
    funext i
    exact congrArg x (finProdFinEquiv.apply_symm_apply i)

structure Family where
  input : ℕ → ℕ
  output : ℕ → ℕ
  compresses : ∀ n, output n < input n
  Key : ℕ → Type
  keygen : (n : ℕ) → PMF (Key n)
  hash : (n : ℕ) → Key n → Bits (input n) → Bits (output n)
  Attack : Type
  Memory : Attack → ℕ → Type
  first : (A : Attack) → (n : ℕ) → PMF
    (Blocks (input n) (compressionCopies n (input n) (output n)) × Memory A n)
  second : (A : Attack) → (n : ℕ) → Key n → Bits (input n) →
    Blocks (input n) (compressionCopies n (input n) (output n)) → Memory A n →
    PMF (Option (Blocks (input n) (compressionCopies n (input n) (output n))))

namespace Family

variable (F : Family)

abbrev copies (n : ℕ) : ℕ := compressionCopies n (F.input n) (F.output n)
abbrev width (n : ℕ) : ℕ := F.copies n * F.input n
abbrev outputWidth (n : ℕ) : ℕ := F.copies n * F.output n

theorem gap (n : ℕ) : n ≤ F.width n - F.outputWidth n := compression_gap (F.compresses n)

theorem width_ge (n : ℕ) : n ≤ F.width n := compression_width (F.compresses n)

def blockGame (A : F.Attack) (n : ℕ) : Game (F.input n) (F.copies n) where
  Key := F.Key n
  Memory := F.Memory A n
  keygen := F.keygen n
  hash K x := List.ofFn (F.hash n K x)
  first := F.first A n
  second := F.second A n

def shiftedHash (n : ℕ) (key : F.Key n × Bits (F.input n)) (x : Bits (F.width n)) : Message :=
  List.ofFn (pack (d := F.output n) (m := F.copies n)
    (fun i => F.hash n key.1 (shift (pack.symm x i) key.2)))

theorem shiftedHash_length (n : ℕ) (key : F.Key n × Bits (F.input n)) (x : Bits (F.width n)) :
    (F.shiftedHash n key x).length = F.outputWidth n := by simp [shiftedHash]

def targetHashGame : TargetHashGame where
  width := F.width
  Key n := F.Key n × Bits (F.input n)
  keygen n := (F.keygen n).bind fun K => (PMF.uniformOfFintype (Bits (F.input n))).map (K, ·)
  hash := F.shiftedHash
  Attack := F.Attack
  Memory := F.Memory
  first A n := (F.first A n).map fun (x, memory) => (pack x, memory)
  second A n key x memory := (F.second A n key.1 key.2 (pack.symm x) memory).map (Option.map pack)

private theorem shiftedHash_eq_iff (A : F.Attack) (n : ℕ)
    (K : F.Key n) (s : Bits (F.input n)) (x x' : Blocks (F.input n) (F.copies n)) :
    F.shiftedHash n (K, s) (pack x') = F.shiftedHash n (K, s) (pack x) ↔
      (F.blockGame A n).blockHash K s x' = (F.blockGame A n).blockHash K s x := by
  simp only [shiftedHash, Equiv.symm_apply_apply, List.ofFn_inj, Equiv.apply_eq_iff_eq]
  simp only [Game.blockHash, blockGame, funext_iff, List.ofFn_inj]

theorem experiment (A : F.Attack) (n : ℕ) :
    F.targetHashGame.experiment A n = (F.blockGame A n).blockExperiment := by
  unfold TargetHashGame.experiment Game.blockExperiment
  simp only [targetHashGame, blockGame, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  congr 1
  funext xm
  obtain ⟨x, memory⟩ := xm
  simp only [Equiv.symm_apply_apply, PMF.map_comp, Function.comp_def]
  congr 1
  funext K
  congr 1
  funext s
  congr 1
  funext candidate
  cases candidate with
  | none =>
    simp only [Option.map_none, Game.accepts]
    exact (decide_false _).symm
  | some x' =>
    simp only [Option.map_some, Game.accepts]
    change decide (pack x' ≠ pack x ∧
        F.shiftedHash n (K, s) (pack x') = F.shiftedHash n (K, s) (pack x)) =
      @decide (x' ≠ x ∧
        (F.blockGame A n).blockHash K s x' = (F.blockGame A n).blockHash K s x)
        (Classical.propDecidable _)
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact and_congr (not_congr ⟨fun h => pack.injective h, fun h => congrArg pack h⟩)
      (F.shiftedHash_eq_iff A n K s x x')

theorem experiment_true (A : F.Attack) (n : ℕ) :
    F.targetHashGame.experiment A n true = (F.blockGame A n).blockSuccess :=
  congrArg (· true) (F.experiment A n) |>.trans ((F.blockGame A n).blockExperiment_true)

private def baseCheck (n : ℕ) (K : F.Key n) (y : Bits (F.input n)) :
    Option (Bits (F.input n)) → Bool
  | none => false
  | some y' => decide (y' ≠ y ∧ F.hash n K y' = F.hash n K y)

/-- Response of the concrete reduction to the independent key and the
previously announced uniform classical target. -/
def baseResponse (A : F.Attack) (n : ℕ) (K : F.Key n) (y : Bits (F.input n)) :
    PMF (Option (Bits (F.input n))) :=
  (PMF.uniformOfFintype (Fin (paddedSize (F.copies n)))).bind fun i =>
    (F.blockGame A n).reduce i y K

def baseExperiment (n : ℕ) (first : PMF (Bits (F.input n)))
    (second : F.Key n → Bits (F.input n) → PMF (Option (Bits (F.input n)))) : PMF Bool :=
  first.bind fun y => (F.keygen n).bind fun K => (second K y).map (F.baseCheck n K y)

theorem baseExperiment_uniform_response (A : F.Attack) (n : ℕ) :
    F.baseExperiment n (PMF.uniformOfFintype (Bits (F.input n))) (F.baseResponse A n) =
      (F.blockGame A n).baseExperiment (paddedSize (F.copies n)) := by
  unfold baseExperiment Game.baseExperiment baseResponse
  simp only [PMF.map_bind]
  congr 1
  funext y
  congr 1
  funext K
  congr 1
  funext i
  congr 1
  funext candidate
  cases candidate <;> simp [baseCheck, Game.baseAccept, blockGame]

end Family

/-- For every attack, fix one simulation across all lengths. Its first stage produces a
uniform classical target before the key is drawn. -/
structure ClassicalTargetReduction {d : ℕ → ℕ} (F : Family) (M : ComputationModel d)
    (f : FunctionFamily d) where
  Attack : Type
  first : Attack → (n : ℕ) → PMF (Bits (F.input n))
  second : Attack → (n : ℕ) → F.Key n → Bits (F.input n) → PMF (Option (Bits (F.input n)))
  simulate : F.Attack → Attack
  simulate_first : ∀ A n, first (simulate A) n = PMF.uniformOfFintype (Bits (F.input n))
  simulate_second : ∀ A n, second (simulate A) n = F.baseResponse A n
  invert : ∀ (A : Attack) (k : ℕ),
    (∃ᶠ (n : ℕ) in atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤
      F.baseExperiment n (first A n) (second A n) true) →
    ∃ (I : M.UniformQPT) (j : ℕ), ∃ᶠ n in atTop,
      (↑(n + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ inversionProbability f (M.run I) n

/-- The native shift and block repetition reduce to the base hash; no
shifted-hash-to-OWF implication is assumed here. -/
theorem Family.hashReduction {d : ℕ → ℕ} (F : Family) {M : ComputationModel d}
    {f : FunctionFamily d} (R : ClassicalTargetReduction F M f)
    (A : F.Attack) (k : ℕ)
    (h : ∃ᶠ (n : ℕ) in atTop, (↑(n + 1) : ℝ≥0∞)⁻¹ ^ k ≤ F.targetHashGame.experiment A n true) :
    ∃ (I : M.UniformQPT) (j : ℕ), ∃ᶠ n in atTop,
      (↑(n + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ j ≤ inversionProbability f (M.run I) n := by
  let p (n : ℕ) := (F.blockGame A n).blockSuccess
  let q (n : ℕ) := (F.blockGame A n).baseSuccess (paddedSize (F.copies n))
  have hp : ¬ Negligible p := by
    refine not_negligible_iff_frequently_inv_pow_le.mpr ⟨k, h.mono ?_⟩
    intro n hn
    rw [F.experiment_true] at hn
    exact hn
  have hloss : ∀ᶠ n in atTop, p n / (paddedSize (F.copies n) : ℝ≥0∞) ≤ q n :=
    Eventually.of_forall (fun n => (F.blockGame A n).blockSuccess_div_le_paddedBaseSuccess)
  have hpoly : ∃ l : ℕ, ∀ᶠ n in atTop, paddedSize (F.copies n) ≤ (n + 1) ^ l :=
    ⟨2, (eventually_ge_atTop (1 : ℕ)).mono (fun n hn =>
      paddedSize_compressionCopies_le hn (F.compresses n))⟩
  obtain ⟨j, hj⟩ := not_negligible_iff_frequently_inv_pow_le.mp
    (not_negligible_base_of_block hloss hpoly hp)
  apply R.invert (R.simulate A) j
  apply hj.mono
  intro n hn
  rw [R.simulate_first, R.simulate_second, F.baseExperiment_uniform_response]
  exact hn

end

end OwfCommit.NativeTargetHash
