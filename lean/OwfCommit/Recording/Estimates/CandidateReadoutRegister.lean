import OwfCommit.Recording.Estimates.CandidateDilation
import OwfCommit.Binding.FiniteFlagPhase

/-! Relocate an already recorded candidate register using addressed CNOTs.
The input may contain a superposition entangled with any spectator wires. -/
namespace OwfCommit.CandidateReadoutRegister

open Matrix SimulatorCost TwoPhaseCommitment ProverInstruments SourceStopExecution
open FiniteGateSet FiniteFlagPhase SZKPhaseToggle UniformInverter

def wire {n q : ℕ} (R : Readout) (fits : R.Fits n q) : Fin (n+1) → Fin q :=
  Fin.cons ⟨R.flag,fits.1⟩ (fun i => ⟨R.first+i.val,by have := fits.2.1; omega⟩)

private theorem wire_injective {n q : ℕ} (R : Readout) (fits : R.Fits n q) :
    Function.Injective (wire R fits) := by
  intro i j eq
  have v := congrArg Fin.val eq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · change R.flag = R.first+_ at v
    rcases fits.2.2 with h | h <;> omega
  · change R.first+_ = R.flag at v
    rcases fits.2.2 with h | h <;> omega
  · rename_i i j
    change R.first+i.val = R.first+j.val at v
    exact congrArg Fin.succ (Fin.ext (by omega) : i = j)

/-- Each register contains a flag followed (in the index type) by the
candidate wires. All physical addresses of the two registers are disjoint. -/
structure Registers (n q : ℕ) where
  source : Readout
  target : Readout
  sourceFits : source.Fits n q
  targetFits : target.Fits n q
  disjoint : ∀ i j, wire source sourceFits i ≠ wire target targetFits j

variable {n q : ℕ} (R : Registers n q)

abbrev src (i : Fin (n+1)) : Fin q := wire R.source R.sourceFits i
abbrev dst (i : Fin (n+1)) : Fin q := wire R.target R.targetFits i

private def swapBits (a b : Fin q) (ne : a ≠ b) : List (Toggle (Fin q)) :=
  [cxToggle a b ne,cxToggle b a ne.symm,cxToggle a b ne]

private theorem swap_target (a b : Fin q) (ne : a ≠ b) (x : Bits q) :
    execute (swapBits a b ne) x b = x a := by
  cases ha : x a <;> cases hb : x b <;>
    simp [swapBits,execute,Toggle.apply,cxToggle,update,ha,hb,ne,ne.symm]

private theorem swap_other (a b : Fin q) (ne : a ≠ b) (x : Bits q) (k : Fin q)
    (ka : k ≠ a) (kb : k ≠ b) : execute (swapBits a b ne) x k = x k := by
  simp [swapBits,execute,Toggle.apply,cxToggle,update,ka,kb]

private def moves (indices : List (Fin (n+1))) : List (Toggle (Fin q)) :=
  indices.flatMap (fun i => swapBits (src R i) (dst R i) (R.disjoint i i))

private theorem moves_target (indices : List (Fin (n+1))) (distinct : indices.Nodup)
    (x : Bits q) (i : Fin (n+1)) :
    execute (moves R indices) x (dst R i) = if i ∈ indices then x (src R i) else x (dst R i) := by
  induction indices generalizing x with
  | nil => rfl
  | cons j rest ih =>
    change execute (swapBits (src R j) (dst R j) (R.disjoint j j) ++ moves R rest) x _ = _
    rw [execute_append,ih distinct.of_cons]
    by_cases eq : i = j
    · subst j
      rw [ite_eq_right (List.nodup_cons.mp distinct).1,ite_eq_left List.mem_cons_self,swap_target]
    · have left : src R i ≠ src R j := fun h => eq (wire_injective _ _ h)
      have right : dst R i ≠ dst R j := fun h => eq (wire_injective _ _ h)
      simp [List.mem_cons,eq,swap_other _ _ _ _ _ left (R.disjoint i j),
        swap_other _ _ _ _ _ (R.disjoint j i).symm right]

private def toggles : List (Toggle (Fin q)) := moves R (List.finRange (n+1))

def moveWord : WireWord q := reversibleWord (toggles R)

theorem moveWord_gates : moveWord R = (List.finRange (n+1)).flatMap fun i =>
    [stepOf (.cnot (src R i) (dst R i) (R.disjoint i i)),
      stepOf (.cnot (dst R i) (src R i) (R.disjoint i i).symm),
      stepOf (.cnot (src R i) (dst R i) (R.disjoint i i))] := by
  simp [moveWord,toggles,moves,swapBits,reversibleWord,List.map_flatMap,lowerToggle,cxToggle]

theorem moveWord_length : (moveWord R).length = 3*(n+1) := by
  simp [moveWord,toggles,moves,swapBits,List.length_flatMap,Nat.mul_comm]

theorem move_target (x : Bits q) (i : Fin (n+1)) :
    execute (toggles R) x (dst R i) = x (src R i) := by
  simpa [toggles] using moves_target R _ (List.nodup_finRange (n+1)) x i

theorem move_spectator (x : Bits q) (k : Fin q)
    (notSrc : ∀ i, k ≠ src R i) (notDst : ∀ i, k ≠ dst R i) :
    execute (toggles R) x k = x k := by
  unfold toggles
  generalize List.finRange (n+1) = indices
  induction indices generalizing x with
  | nil => rfl
  | cons i rest ih =>
    change execute (swapBits (src R i) (dst R i) (R.disjoint i i) ++ moves R rest) x k = _
    rw [execute_append,ih,swap_other _ _ _ _ _ (notSrc i) (notDst i)]

open CandidateDilation
open private OwfCommit.FiniteFlagPhase.execPerm OwfCommit.FiniteFlagPhase.execPerm_apply
  from OwfCommit.Binding.FiniteFlagPhase
open private OwfCommit.CandidateDilation.embedded_in_range from OwfCommit.Recording.Estimates.CandidateDilation
open private OwfCommit.UniformInverter.state_eq OwfCommit.UniformInverter.run_gram from OwfCommit.OneWayness.UniformInverter

noncomputable section

def basisPermutation : Equiv.Perm (Fin (2^q)) :=
  (basis q).permCongr (OwfCommit.FiniteFlagPhase.execPerm (toggles R))

private theorem move_state (ρ : State (2^q)) :
    runState (moveWord R) ρ = embedded (basisPermutation R).toEmbedding ρ := by
  apply OwfCommit.UniformInverter.state_eq
  rw [runState_density,moveWord,reversibleWord_exact]
  rfl

/-- The physical word permutes every matrix entry, including coherences
between different candidates, abort, and spectator configurations. -/
theorem move_density (ρ : State (2^q)) (i j : Fin (2^q)) :
    (runState (moveWord R) ρ).density (basisPermutation R i) (basisPermutation R j) = ρ.density i j := by
  rw [move_state]
  exact OwfCommit.CandidateDilation.embedded_in_range (basisPermutation R).toEmbedding ρ i j

private theorem read_move (j : Fin (2^q)) :
    R.target.read n q (basisPermutation R j) = R.source.read n q j := by
  obtain ⟨x,rfl⟩ := (basis q).surjective j
  have perm : basisPermutation R (basis q x) = basis q (execute (toggles R) x) := by
    simp only [basisPermutation,Equiv.permCongr_apply,Equiv.symm_apply_apply,
      OwfCommit.FiniteFlagPhase.execPerm_apply]
  rw [perm,Readout.read_basis _ R.targetFits,Readout.read_basis _ R.sourceFits]
  change (if execute (toggles R) x (dst R 0) then
    some (fun i : Fin n => execute (toggles R) x (dst R i.succ)) else none) =
    (if x (src R 0) then some (fun i : Fin n => x (src R i.succ)) else none)
  simp only [move_target]

/-- Directly read only the specified flag and payload. All other wires
are discarded, and a false flag returns `none`. -/
def readLaw (R : Readout) (ρ : State (2^q)) : PMF (Option (Bits n)) :=
  (Quantum.basis ρ).map (R.read n q)

theorem direct_no_gates (reader : Readout) (ρ : State (2^q)) :
    readLaw (n := n) reader (runState [] ρ) = readLaw reader ρ := by
  have idle : runState [] ρ = ρ := by
    apply OwfCommit.UniformInverter.state_eq
    simp [run]
  rw [idle]

theorem move_readLaw (ρ : State (2^q)) :
    readLaw (n := n) R.target (runState (moveWord R) ρ) = readLaw R.source ρ := by
  rw [readLaw,move_state,embedded_basis,PMF.map_comp,readLaw]
  exact congrArg (PMF.map · _) (funext (read_move R))

/-- The inverse uses the same number of CNOTs and restores the unmeasured
joint register exactly. -/
theorem restore (ρ : State (2^q)) : runState (backward (moveWord R)) (runState (moveWord R) ρ) = ρ := by
  apply OwfCommit.UniformInverter.state_eq
  rw [runState_density,runState_density,run_backward,Matrix.conjTranspose_conjTranspose]
  let U := run (moveWord R)
  change Uᴴ * (U * ρ.density * Uᴴ) * U = _
  calc
    _ = (Uᴴ * U) * ρ.density * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [OwfCommit.UniformInverter.run_gram,Matrix.one_mul,Matrix.mul_one]

@[simp] theorem restore_length : (backward (moveWord R)).length = 3*(n+1) := by
  simpa only [backward,List.length_map,List.length_reverse] using moveWord_length R

/-- The recording invariant is supplied by the forward implementation.
It is checked only on basis values with nonzero weight. -/
theorem direct_report (reader : Readout) (ρ : State (2^q)) (report : Fin (2^q) → Option (Bits n))
    (records : ∀ j ∈ (Quantum.basis ρ).support, reader.read n q j = report j) :
    readLaw reader ρ = (Quantum.basis ρ).map report := by
  classical
  ext a
  rw [readLaw,PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro j
  by_cases h : j ∈ (Quantum.basis ρ).support
  · rw [records j h]
  · have zero : Quantum.basis ρ j = 0 := by simpa [PMF.mem_support_iff] using h
    simp [zero]

theorem move_report (ρ : State (2^q)) (report : Fin (2^q) → Option (Bits n))
    (records : ∀ j ∈ (Quantum.basis ρ).support, R.source.read n q j = report j) :
    readLaw R.target (runState (moveWord R) ρ) = (Quantum.basis ρ).map report :=
  (move_readLaw R ρ).trans (direct_report R.source ρ report records)

/-- The earlier forward program supplies the native report, and the terminal
wire readout just returns its law. -/
theorem native_law {m : ℕ} (P : HeavyParentInstrument.Program (Option (Bits n)) m) (initial : State m)
    (ρ : State (2^q)) (report : Fin (2^q) → Option (Bits n))
    (records : ∀ j ∈ (Quantum.basis ρ).support, R.source.read n q j = report j)
    (nativeReport : (Quantum.basis ρ).map report = CHVJointOracle.labels P initial) :
    readLaw R.target (runState (moveWord R) ρ) = CHVJointOracle.labels P initial :=
  (move_report R ρ report records).trans nativeReport

end
end OwfCommit.CandidateReadoutRegister
