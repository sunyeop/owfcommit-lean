import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionSelectorCompare

/-! Execute an addressed instruction dictionary from a saved binary index.
Every comparison uncomputes its enable bit before the next entry. -/
namespace OwfCommit.AdaptiveInstructionSelector

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open AdaptiveInstructionLayer (sector)
open AdaptiveInstructionSelectorCompare
open CHVStartupWirePadding (padWord)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.AdaptiveInstructionLayer.coord
  OwfCommit.AdaptiveInstructionLayer.controlled_initialized from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer
open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream

private def block {q w : ℕ} (key : Bits w) (code : Word q) : Word (q+w+2) :=
  compare (q := q) key ++ OpeningNativeControl.word (padWord w code) ++ compare (q := q) key

/-- Test each dictionary key, execute on equality, and undo the test. The
register stores only the binary key and two reusable work bits. -/
def word {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) : Word (q+w+2) :=
  (List.finRange s).flatMap (fun i => block (keys i) (D i))

def raw {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) : List RawStep :=
  (word D keys).map GateStream.rawStep

@[simp] theorem decode_raw {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) :
    (raw D keys).mapM (decodeStep (q+w+2)) = some (word D keys) :=
  OwfCommit.GateStream.validate_word_raw _

private theorem block_length {q w : ℕ} (key : Bits w) (code : Word q) :
    (block key code).length ≤ 2*(2*w+(w+1)^3)+64*code.length := by
  have compareBound := compare_length (q := q) key
  have controlBound := OpeningNativeControl.word_length (padWord w code)
  rw [CHVStartupWirePadding.padWord_length] at controlBound
  simp only [block,List.length_append]
  omega

theorem word_length {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) :
    (word D keys).length ≤ 2*(2*w+(w+1)^3)*s + 64*∑ i : Fin s, (D i).length := by
  have count (slots : List (Fin s)) : (slots.flatMap (fun i => block (keys i) (D i))).length ≤
      2*(2*w+(w+1)^3)*slots.length + 64*(slots.map (fun i => (D i).length)).sum := by
    induction slots with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons,
        Nat.mul_succ,Nat.mul_add 64]
      have head := block_length (keys i) (D i)
      omega
  have h := count (List.finRange s)
  simpa [word,List.finRange,List.sum_ofFn] using h

/-- Binary encodings use only the number of bits needed to index `s` entries. -/
def binaryEncoding (s : ℕ) : Fin s ↪ Bits (Nat.clog 2 s) :=
  (Fin.castLEEmb (Nat.le_pow_clog Nat.one_lt_two s)).trans (basis (Nat.clog 2 s)).symm.toEmbedding

theorem binaryEncoding_value (s : ℕ) (i : Fin s) :
    (basis (Nat.clog 2 s) (binaryEncoding s i)).val = i.val := by
  let j := Fin.castLE (Nat.le_pow_clog Nat.one_lt_two s) i
  change ((basis (Nat.clog 2 s)) ((basis (Nat.clog 2 s)).symm j)).val = j.val
  exact congrArg (fun k : Fin (2^Nat.clog 2 s) => k.val) ((basis (Nat.clog 2 s)).apply_symm_apply j)

noncomputable section
open scoped Classical

local notation "J[" q "," p "," b "]" => ProverResponseLaw.insert (OwfCommit.AdaptiveInstructionLayer.coord q p b)
local notation "E[" q "," p "]" => ProverResponseLaw.insert (sector q p)

private theorem block_initialized {q w : ℕ} (key p : Bits w) (code : Word q) :
    run (block key code) * E[q,p] = E[q,p] * run (if p = key then code else []) := by
  change run (compare (q := q) key ++ OpeningNativeControl.word (padWord w code) ++ compare (q := q) key) *
    J[q,p,false] = _
  simp only [run_append,Matrix.mul_assoc,compare_initialized,OwfCommit.AdaptiveInstructionLayer.controlled_initialized]
  rw [← Matrix.mul_assoc,compare_initialized]
  by_cases matching : p = key <;> simp [matching,run,sector]

private def selectedWithin {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (p : Bits w)
    (slots : List (Fin s)) : Word q :=
  slots.flatMap (fun i => if p = keys i then D i else [])

def selected {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (p : Bits w) : Word q :=
  selectedWithin D keys p (List.finRange s)

theorem initialized {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (p : Bits w) :
    run (word D keys) * E[q,p] = E[q,p] * run (selected D keys p) := by
  have point (slots : List (Fin s)) : run (slots.flatMap (fun i => block (keys i) (D i))) * E[q,p] =
      E[q,p] * run (selectedWithin D keys p slots) := by
    induction slots with
    | nil => simp [selectedWithin,run]
    | cons i rest ih =>
      simp only [selectedWithin,List.flatMap_cons,run_append]
      rw [Matrix.mul_assoc,block_initialized,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
      rfl
  exact point _

theorem selected_key {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (i : Fin s) :
    selected D keys (keys i) = D i := by
  have pick (slots : List (Fin s)) (different : slots.Nodup) :
      selectedWithin D keys (keys i) slots = if i ∈ slots then D i else [] := by
    induction slots with
    | nil => simp [selectedWithin]
    | cons j rest ih =>
      change (if keys i = keys j then D j else []) ++ selectedWithin D keys (keys i) rest = _
      rw [ih different.of_cons]
      by_cases same : i = j
      · subst j
        simp [(List.nodup_cons.mp different).1]
      · have apart : keys i ≠ keys j := fun eq => same (keys.injective eq)
        simp [same,apart]
  simpa [selected] using pick (List.finRange s) (List.nodup_finRange s)

theorem selected_unmatched {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (p : Bits w)
    (unmatched : ∀ i, p ≠ keys i) : selected D keys p = [] := by
  simp [selected,selectedWithin,unmatched]

theorem initialized_key {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (i : Fin s) :
    run (word D keys) * E[q,keys i] = E[q,keys i] * run (D i) := by
  rw [initialized,selected_key]

theorem initialized_unmatched {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (p : Bits w)
    (unmatched : ∀ i, p ≠ keys i) : run (word D keys) * E[q,p] = E[q,p] := by
  rw [initialized,selected_unmatched D keys p unmatched,run,Matrix.mul_one]

theorem binary_unmatched {s : ℕ} (p : Bits (Nat.clog 2 s)) (outside : s ≤ (basis (Nat.clog 2 s) p).val) :
    ∀ i : Fin s, p ≠ binaryEncoding s i := by
  intro i eq
  rw [eq,binaryEncoding_value] at outside
  exact Nat.not_le_of_gt i.isLt outside

/-- Preserve every cross-sector block, with any untouched reference. Thus
the selector implements the coherent gate for a superposition of indices. -/
theorem block_with_reference {q s w : ℕ} (D : Fin s → Word q) (keys : Fin s ↪ Bits w) (r : ℕ)
    (a b : Bits w) (ρ : Operator (2^q*r)) :
    let U := RewindCircuit.extend r (run (word D keys))
    let Ea := RewindCircuit.extend r E[q,a]
    let Eb := RewindCircuit.extend r E[q,b]
    let A := RewindCircuit.extend r (run (selected D keys a))
    let B := RewindCircuit.extend r (run (selected D keys b))
    U * (Ea * ρ * Ebᴴ) * Uᴴ = Ea * (A * ρ * Bᴴ) * Ebᴴ := by
  dsimp only
  have point (p : Bits w) : RewindCircuit.extend r (run (word D keys)) * RewindCircuit.extend r E[q,p] =
      RewindCircuit.extend r E[q,p] * RewindCircuit.extend r (run (selected D keys p)) := by
    rw [← RewindCircuit.extend_mul,← RewindCircuit.extend_mul,initialized]
  calc
    _ = (RewindCircuit.extend r (run (word D keys)) * RewindCircuit.extend r E[q,a]) * ρ *
        (RewindCircuit.extend r (run (word D keys)) * RewindCircuit.extend r E[q,b])ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [point a,point b,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end
end OwfCommit.AdaptiveInstructionSelector
