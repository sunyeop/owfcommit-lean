import OwfCommit.Opening.OpeningNativeControl
import OwfCommit.Extraction.CHV.StartupWirePadding

/-! Apply a dictionary of addressed words against a saved program register.
The register can be coherent. This layer neither reads it by measurement nor
prepares its one-hot code. -/
namespace OwfCommit.AdaptiveInstructionLayer

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open OpeningNativeControl (bits dataWire enableWire scratchWire encoding)
open CHVStartupWirePadding (padWord pairBasis)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open private OwfCommit.OpeningNativeControl.data_ne_enable
  OwfCommit.OpeningNativeControl.enable_ne_scratch from OwfCommit.Opening.OpeningNativeControl
open private OwfCommit.GateStream.validate_word_raw from OwfCommit.Circuits.Gates.GateStream
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse
open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

abbrev savedWire {s : ℕ} (q : ℕ) (i : Fin s) : Fin (q+s+2) := dataWire (Fin.natAdd q i)

private def latch {q s : ℕ} (i : Fin s) : Word (q+s+2) :=
  [stepOf (.cnot (savedWire q i) (enableWire (q+s)) (OwfCommit.OpeningNativeControl.data_ne_enable _))]

private def block {q s : ℕ} (i : Fin s) (code : Word q) : Word (q+s+2) :=
  match code with
  | [] => []
  | g::rest => latch i ++ OpeningNativeControl.word (padWord s (g::rest)) ++ latch i

/-- Emit one controlled copy of each dictionary entry. Empty entries cost
no gates. The same enable and scratch wires are available at every entry. -/
def word {q s : ℕ} (D : Fin s → Word q) : Word (q+s+2) :=
  (List.finRange s).flatMap (fun i => block i (D i))

def raw {q s : ℕ} (D : Fin s → Word q) : List RawStep := (word D).map GateStream.rawStep

@[simp] theorem decode_raw {q s : ℕ} (D : Fin s → Word q) :
    (raw D).mapM (decodeStep (q+s+2)) = some (word D) := OwfCommit.GateStream.validate_word_raw _

private theorem block_length {q s : ℕ} (i : Fin s) (code : Word q) :
    (block i code).length ≤ 66*code.length := by
  cases code with
  | nil => simp [block]
  | cons g rest =>
    have h := OpeningNativeControl.word_length (padWord s (g::rest))
    rw [CHVStartupWirePadding.padWord_length,List.length_cons] at h
    simp only [block,latch,List.length_append,List.length_cons,List.length_nil]
    omega

theorem word_length {q s : ℕ} (D : Fin s → Word q) :
    (word D).length ≤ 66 * ∑ i : Fin s, (D i).length := by
  have count (slots : List (Fin s)) : (slots.flatMap (fun i => block i (D i))).length ≤
      (slots.map (fun i => 66 * (D i).length)).sum := by
    induction slots with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (block_length i (D i)) ih
  have h := count (List.finRange s)
  simpa [word,List.finRange,List.sum_ofFn,Finset.mul_sum] using h

private def programCoord (q : ℕ) {s : ℕ} (p : Bits s) : Fin (2^q) ↪ Fin (2^(q+s)) :=
  ⟨fun j => pairBasis q s (j,basis s p),fun _ _ eq => congrArg Prod.fst ((pairBasis q s).injective eq)⟩

private def coord (q : ℕ) {s : ℕ} (p : Bits s) (b : Bool) : Fin (2^q) ↪ Fin (2^(q+s+2)) :=
  (programCoord q p).trans (encoding b)

/-- All private basis columns with the chosen saved program, and with both
shared work bits set to zero. -/
def sector (q : ℕ) {s : ℕ} (p : Bits s) : Fin (2^q) ↪ Fin (2^(q+s+2)) := coord q p false

@[simp] private theorem coord_at {q s : ℕ} (p : Bits s) (b : Bool) (x : Bits q) :
    coord q p b (basis q x) = basis (q+s+2) (bits b (Fin.append x p)) := by
  change encoding b (pairBasis q s (basis q x,basis s p)) = _
  simp

private theorem latch_bits {q s : ℕ} (x : Bits q) (p : Bits s) (b : Bool) (i : Fin s) :
    Function.update (bits b (Fin.append x p)) (enableWire (q+s))
      (xor (bits b (Fin.append x p) (enableWire (q+s))) (bits b (Fin.append x p) (savedWire q i))) =
        bits (xor b (p i)) (Fin.append x p) := by
  simp only [OpeningNativeControl.bits_enable,OpeningNativeControl.bits_data,Fin.append_right]
  funext k
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) k
  · rw [Function.update_of_ne (OwfCommit.OpeningNativeControl.data_ne_enable j)]
    simp
  · fin_cases j
    · change Function.update (bits b (Fin.append x p)) (enableWire (q+s)) (xor b (p i)) (enableWire (q+s)) =
        bits (xor b (p i)) (Fin.append x p) (enableWire (q+s))
      simp
    · change Function.update (bits b (Fin.append x p)) (enableWire (q+s)) (xor b (p i)) (scratchWire (q+s)) =
        bits (xor b (p i)) (Fin.append x p) (scratchWire (q+s))
      rw [Function.update_of_ne (OwfCommit.OpeningNativeControl.enable_ne_scratch _).symm]
      simp

noncomputable section
open scoped Classical

local notation "J[" q "," p "," b "]" => ProverResponseLaw.insert (coord q p b)
local notation "E[" q "," p "]" => ProverResponseLaw.insert (sector q p)

private theorem latch_initialized {q s : ℕ} (i : Fin s) (p : Bits s) (b : Bool) :
    run (latch (q := q) i) * J[q,p,b] = J[q,p,xor b (p i)] := by
  ext j k : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective k
  obtain ⟨y,rfl⟩ := (basis (q+s+2)).surjective j
  rw [OwfCommit.NativeResponseSectors.multiply_insert,coord_at]
  simp only [latch,run,Matrix.one_mul,step_forward,cnot_entry,latch_bits,ProverResponseLaw.insert,
    coord_at,(basis (q+s+2)).injective.eq_iff]

private theorem padding_initialized {q s : ℕ} (code : Word q) (p : Bits s) :
    run (padWord s code) * ProverResponseLaw.insert (programCoord q p) =
      ProverResponseLaw.insert (programCoord q p) * run code := by
  ext j k : 1
  obtain ⟨⟨a,v⟩,rfl⟩ := (pairBasis q s).surjective j
  rw [OwfCommit.NativeResponseSectors.multiply_insert]
  change run (padWord s code) (pairBasis q s (a,v)) (pairBasis q s (k,basis s p)) = _
  rw [CHVStartupWirePadding.run_pad_entry]
  by_cases h : v = basis s p
  · subst v
    rw [ite_eq_left rfl]
    exact (OwfCommit.NativeResponseSectors.insert_mul_entry (run code) (programCoord q p) a k).symm
  · rw [ite_eq_right h,OwfCommit.NativeResponseSectors.insert_mul_outside]
    rintro ⟨u,same⟩
    exact h (congrArg Prod.snd ((pairBasis q s).injective same)).symm

private theorem controlled_initialized {q s : ℕ} (code : Word q) (p : Bits s) (b : Bool) :
    run (OpeningNativeControl.word (padWord s code)) * J[q,p,b] = J[q,p,b] * (if b then run code else 1) := by
  unfold coord
  rw [← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,OpeningNativeControl.initialized,
    Matrix.mul_assoc]
  cases b
  · simp
  · rw [ite_eq_left rfl,padding_initialized,Matrix.mul_assoc]
    rfl

private theorem block_initialized {q s : ℕ} (i : Fin s) (code : Word q) (p : Bits s) :
    run (block i code) * E[q,p] = E[q,p] * run (if p i then code else []) := by
  cases code with
  | nil => simp [block,run]
  | cons g rest =>
    change run (latch i ++ OpeningNativeControl.word (padWord s (g::rest)) ++ latch i) * J[q,p,false] = _
    simp only [run_append,Matrix.mul_assoc,latch_initialized,controlled_initialized]
    rw [← Matrix.mul_assoc,latch_initialized]
    cases p i <;> simp [run,sector]

private def selectedWithin {q s : ℕ} (D : Fin s → Word q) (p : Bits s) (slots : List (Fin s)) : Word q :=
  slots.flatMap (fun i => if p i then D i else [])

/-- In a program sector with several asserted bits, called entries execute
in dictionary order. A one-hot program selects exactly one entry. -/
def selected {q s : ℕ} (D : Fin s → Word q) (p : Bits s) : Word q := selectedWithin D p (List.finRange s)

theorem initialized {q s : ℕ} (D : Fin s → Word q) (p : Bits s) :
    run (word D) * E[q,p] = E[q,p] * run (selected D p) := by
  have h (slots : List (Fin s)) : run (slots.flatMap (fun i => block i (D i))) * E[q,p] =
      E[q,p] * run (selectedWithin D p slots) := by
    induction slots with
    | nil => simp [selectedWithin,run]
    | cons i rest ih =>
      simp only [selectedWithin,List.flatMap_cons,run_append]
      rw [Matrix.mul_assoc,block_initialized,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
      rfl
  exact h _

def oneHot {s : ℕ} (i : Fin s) : Bits s := fun j => decide (j = i)

theorem selected_oneHot {q s : ℕ} (D : Fin s → Word q) (i : Fin s) : selected D (oneHot i) = D i := by
  have h (slots : List (Fin s)) (nodup : slots.Nodup) :
      selectedWithin D (oneHot i) slots = if i ∈ slots then D i else [] := by
    induction slots with
    | nil => simp [selectedWithin]
    | cons j rest ih =>
      have tail := (List.nodup_cons.mp nodup).2
      change (if oneHot i j then D j else []) ++ selectedWithin D (oneHot i) rest = _
      rw [ih tail]
      by_cases eq : j = i
      · subst j
        simp [oneHot,(List.nodup_cons.mp nodup).1]
      · have reverse : i ≠ j := fun equal => eq equal.symm
        simp [oneHot,eq,reverse]
  simpa [selected] using h (List.finRange s) (List.nodup_finRange s)

/-- The whole initialized one-hot sector is exact, including restoration
of the saved program, shared enable, and clean scratch wires. -/
theorem oneHot_initialized {q s : ℕ} (D : Fin s → Word q) (i : Fin s) :
    run (word D) * E[q,oneHot i] = E[q,oneHot i] * run (D i) := by
  rw [initialized,selected_oneHot]

/-- Off-diagonal blocks between different program encodings are transformed
coherently, even with an arbitrary untouched reference register. -/
theorem block_with_reference {q s : ℕ} (D : Fin s → Word q) (r : ℕ) (a b : Bits s)
    (ρ : Operator (2^q*r)) :
    let U := RewindCircuit.extend r (run (word D))
    let Ea := RewindCircuit.extend r E[q,a]
    let Eb := RewindCircuit.extend r E[q,b]
    let A := RewindCircuit.extend r (run (selected D a))
    let B := RewindCircuit.extend r (run (selected D b))
    U * (Ea * ρ * Ebᴴ) * Uᴴ = Ea * (A * ρ * Bᴴ) * Ebᴴ := by
  dsimp only
  have point (p : Bits s) : RewindCircuit.extend r (run (word D)) * RewindCircuit.extend r E[q,p] =
      RewindCircuit.extend r E[q,p] * RewindCircuit.extend r (run (selected D p)) := by
    rw [← RewindCircuit.extend_mul,← RewindCircuit.extend_mul,initialized]
  calc
    _ = (RewindCircuit.extend r (run (word D)) * RewindCircuit.extend r E[q,a]) * ρ *
        (RewindCircuit.extend r (run (word D)) * RewindCircuit.extend r E[q,b])ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [point a,point b,Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]

end
end OwfCommit.AdaptiveInstructionLayer
