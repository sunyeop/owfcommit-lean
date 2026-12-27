import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayerDictionary
import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionSelector

/-! A binary addressed selector for the actual fixed-alphabet single-gate
dictionary, including inverse instructions. -/
namespace OwfCommit.AdaptiveInstructionSelectorDictionary

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open AdaptiveInstructionLayer (sector)
open AdaptiveInstructionLayerDictionary (instructions instructions_length instructions_complete entry)
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

abbrev count (q : ℕ) : ℕ := (instructions q).length

abbrev width (q : ℕ) : ℕ := Nat.clog 2 (count q)

def key (q : ℕ) : Fin (count q) ↪ Bits (width q) :=
  AdaptiveInstructionSelector.binaryEncoding (count q)

theorem key_value (q : ℕ) (i : Fin (count q)) : (basis (width q) (key q i)).val = i.val :=
  AdaptiveInstructionSelector.binaryEncoding_value (count q) i

/-- Gates on the data, the saved binary instruction, and two work bits. -/
def word (q : ℕ) : Word (q + width q + 2) :=
  AdaptiveInstructionSelector.word (entry q) (key q)

theorem word_length (q : ℕ) :
    (word q).length ≤ 2 * (2 * width q + (width q + 1)^3) * count q + 64 * count q := by
  have h := AdaptiveInstructionSelector.word_length (entry q) (key q)
  simpa [word, entry] using h

private theorem count_le (q : ℕ) : count q ≤ 10 * (q + 1)^3 := by
  refine (instructions_length q).trans ?_
  nlinarith [show 0 ≤ q*q by exact Nat.zero_le _, show 0 ≤ q*(q*q) by exact Nat.zero_le _]

theorem width_le (q : ℕ) : width q ≤ 3*q+4 := by
  apply Nat.clog_le_of_le_pow
  have hx : q+1 ≤ (2 : ℕ)^q := Nat.lt_two_pow_self
  calc
    count q ≤ 10 * (q+1)^3 := count_le q
    _ ≤ 16 * ((2 : ℕ)^q)^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hx 3)
    _ = 2^(3*q+4) := by
      rw [← pow_mul, Nat.mul_comm 3 q, pow_add]
      exact Nat.mul_comm _ _

theorem word_length_polynomial (q : ℕ) : (word q).length ≤ 3300 * (q+1)^6 := by
  have hw : width q ≤ 4*(q+1) := (width_le q).trans (by omega)
  have hwidth : width q+1 ≤ 5*(q+1) := by omega
  have hcubed : q+1 ≤ (q+1)^3 := by
    have hbase : 1 ≤ q+1 := by omega
    simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 3)
  have hmatch : 2 * width q + (width q+1)^3 ≤ 133 * (q+1)^3 := by
    calc
      2 * width q + (width q+1)^3 ≤ 8 * (q+1)^3 + (5*(q+1))^3 := by
        exact Nat.add_le_add (by omega) (by gcongr)
      _ = 133 * (q+1)^3 := by ring
  have hcount : count q ≤ (q+1)^3 * count q := by
    simpa only [one_mul] using Nat.mul_le_mul_right (count q) (Nat.one_le_pow 3 (q+1) (by omega))
  calc
    (word q).length ≤ 2 * (2 * width q + (width q+1)^3) * count q + 64 * count q := word_length q
    _ ≤ 2 * (133 * (q+1)^3) * count q + 64 * ((q+1)^3 * count q) := by gcongr
    _ = 330 * (q+1)^3 * count q := by ring
    _ ≤ 330 * (q+1)^3 * (10 * (q+1)^3) := by gcongr; exact count_le q
    _ = 3300 * (q+1)^6 := by ring

theorem total_width_le (q : ℕ) : q + width q + 2 ≤ 4*q+6 := by
  have := width_le q
  omega

noncomputable section

private theorem run_entry (q : ℕ) (i : Fin (count q)) :
    run (entry q i) = step ((instructions q).get i) := by
  change (1 : Operator (2^q)) * step ((instructions q).get i) = _
  exact Matrix.one_mul _

/-- Each valid instruction key acts exactly as the corresponding physical
gate on all data columns in its initialized sector. -/
theorem initialized_key (q : ℕ) (i : Fin (count q)) :
    let E := ProverResponseLaw.insert (sector q (key q i))
    run (word q) * E = E * step ((instructions q).get i) := by
  simpa only [word, run_entry] using AdaptiveInstructionSelector.initialized_key (entry q) (key q) i

/-- Every addressed gate and direction has a binary key for its exact
operator in the physical selector. -/
theorem initialized_instruction {q : ℕ} (s : Step gates (2^q)) :
    ∃ i : Fin (count q), (instructions q).get i = s ∧
      let E := ProverResponseLaw.insert (sector q (key q i))
      run (word q) * E = E * step s := by
  obtain ⟨index, inside, get⟩ := List.mem_iff_getElem.mp (instructions_complete s)
  let i : Fin (count q) := ⟨index, inside⟩
  have hi : (instructions q).get i = s := get
  refine ⟨i, hi, ?_⟩
  rw [← hi]
  exact initialized_key q i

theorem initialized_unmatched (q : ℕ) (p : Bits (width q))
    (unmatched : ∀ i, p ≠ key q i) :
    let E := ProverResponseLaw.insert (sector q p)
    run (word q) * E = E :=
  AdaptiveInstructionSelector.initialized_unmatched (entry q) (key q) p unmatched

theorem initialized_valid (q : ℕ) (p : Bits (width q))
    (inside : (basis (width q) p).val < count q) :
    let E := ProverResponseLaw.insert (sector q p)
    run (word q) * E = E * step ((instructions q).get ⟨(basis (width q) p).val, inside⟩) := by
  let i : Fin (count q) := ⟨(basis (width q) p).val, inside⟩
  have same : key q i = p := (basis (width q)).injective (Fin.ext (key_value q i))
  simpa only [same] using initialized_key q i

theorem initialized_invalid (q : ℕ) (p : Bits (width q))
    (outside : count q ≤ (basis (width q) p).val) :
    let E := ProverResponseLaw.insert (sector q p)
    run (word q) * E = E :=
  initialized_unmatched q p (AdaptiveInstructionSelector.binary_unmatched p outside)

/-- Each pair of valid keys acts on the off-diagonal block using the two
actual addressed gates, with any retained reference. -/
theorem block_with_reference (q r : ℕ) (a b : Fin (count q)) (ρ : Operator (2^q*r)) :
    let U := RewindCircuit.extend r (run (word q))
    let Ea := RewindCircuit.extend r (ProverResponseLaw.insert (sector q (key q a)))
    let Eb := RewindCircuit.extend r (ProverResponseLaw.insert (sector q (key q b)))
    let A := RewindCircuit.extend r (step ((instructions q).get a))
    let B := RewindCircuit.extend r (step ((instructions q).get b))
    U * (Ea * ρ * Ebᴴ) * Uᴴ = Ea * (A * ρ * Bᴴ) * Ebᴴ := by
  simpa only [word, AdaptiveInstructionSelector.selected_key, run_entry] using
    AdaptiveInstructionSelector.block_with_reference (entry q) (key q) r (key q a) (key q b) ρ

end
end OwfCommit.AdaptiveInstructionSelectorDictionary
