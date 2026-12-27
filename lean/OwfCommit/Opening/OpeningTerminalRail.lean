import OwfCommit.Opening.OpeningNativeControl

/-! The extra physical enable wire carries the recorded opening's
superposition. Its scratch stays zero through the Hadamard and rotation. -/
namespace OwfCommit.OpeningTerminalRail

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet OpeningNativeControl
open OpeningControlledGate (Word)
open scoped Classical

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private OwfCommit.NativeResponseSectors.multiply_insert OwfCommit.NativeResponseSectors.insert_gram
  from OwfCommit.Extraction.NativeResponseSectors
open private OwfCommit.OpeningNativeControl.data_ne_enable
  OwfCommit.OpeningNativeControl.enable_ne_scratch from OwfCommit.Opening.OpeningNativeControl

noncomputable section

local notation "E[" q "," b "]" => ProverResponseLaw.insert (encoding (q := q) b)

def mixer (q : ℕ) : Word (q+2) := [stepOf (.h (enableWire q))]

private theorem spectators_iff {q : ℕ} (b : Bool) (x : Bits q) (y : Bits (q+2)) :
    (∀ j : {j : Fin (q+2) // j ≠ enableWire q}, y j.val = bits b x j.val) ↔
      y = bits (y (enableWire q)) x := by
  constructor
  · intro h
    funext i
    refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
    · simpa only [bits_data] using h ⟨dataWire j,OwfCommit.OpeningNativeControl.data_ne_enable j⟩
    · fin_cases j
      · exact (bits_enable ..).symm
      · change y (scratchWire q) = bits (y (enableWire q)) x (scratchWire q)
        simpa only [bits_scratch] using h ⟨scratchWire q,
          (OwfCommit.OpeningNativeControl.enable_ne_scratch q).symm⟩
  · rintro h ⟨i,ne⟩
    refine (congrFun h i).trans ?_
    refine Fin.addCases (fun k _ => ?_) (fun k : Fin 2 => fun hk => ?_) i ne
    · simp only [bits_data]
    · fin_cases k
      · exact (hk rfl).elim
      · change bits (y (enableWire q)) x (scratchWire q) = bits b x (scratchWire q)
        simp only [bits_scratch]

theorem mixer_columns {q : ℕ} (b : Bool) :
    run (mixer q) * E[q,b] =
      hMatrix false b • E[q,false] + hMatrix true b • E[q,true] := by
  ext wi xi : 1
  obtain ⟨x,rfl⟩ := (basis q).surjective xi
  obtain ⟨y,rfl⟩ := (basis (q+2)).surjective wi
  rw [OwfCommit.NativeResponseSectors.multiply_insert,encoding_at]
  simp only [mixer,run,Matrix.one_mul,step_forward]
  change (hadamard (enableWire q)).val (basis (q+2) y) (basis (q+2) (bits b x)) = _
  simp only [h_entry,bits_enable,Matrix.add_apply,Matrix.smul_apply,
    ProverResponseLaw.insert,encoding_at,(basis (q+2)).injective.eq_iff,spectators_iff,smul_eq_mul]
  by_cases same : y = bits (y (enableWire q)) x
  · rw [ite_eq_left same]
    cases hb : y (enableWire q)
    · have off : y ≠ bits true x := by
        intro eq
        rw [eq,bits_enable] at hb
        cases hb
      have on : y = bits false x := by simpa only [hb] using same
      simp only [ite_eq_left on,ite_eq_right off,mul_one,mul_zero,add_zero]
    · have off : y ≠ bits false x := by
        intro eq
        rw [eq,bits_enable] at hb
        cases hb
      have on : y = bits true x := by simpa only [hb] using same
      simp only [ite_eq_left on,ite_eq_right off,mul_one,mul_zero,zero_add]
  · have off (v : Bool) : y ≠ bits v x := by
      intro eq
      have enable : y (enableWire q) = v := by simpa only [bits_enable] using congrFun eq (enableWire q)
      exact same (by simpa only [enable] using eq)
    simp only [ite_eq_right same,ite_eq_right (off false),ite_eq_right (off true),mul_zero,zero_add]

/-- Start the two-rail test with the literal Hadamard and apply the
addressed rotation on the upper rail alone. -/
def prepareWord {q : ℕ} (rotation : Word q) : Word (q+2) :=
  mixer q ++ OpeningNativeControl.word rotation

theorem prepare_columns {q : ℕ} (rotation : Word q) :
    run (prepareWord rotation) * E[q,false] =
      (hMatrix false false) • E[q,false] +
        (hMatrix true false) • (E[q,true] * run rotation) := by
  rw [prepareWord,run_append,Matrix.mul_assoc,mixer_columns,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_smul,OpeningNativeControl.initialized,OpeningNativeControl.initialized]
  simp

/-- Undo the literal rotation on the upper rail, then recombine both rails
with the addressed Hadamard. -/
def readWord {q : ℕ} (rotation : Word q) : Word (q+2) :=
  OpeningNativeControl.word (backward rotation) ++ mixer q

theorem read_columns {q : ℕ} (rotation : Word q) (b : Bool) :
    run (readWord rotation) * E[q,b] =
      (hMatrix false b • E[q,false] + hMatrix true b • E[q,true]) *
        (if b then (run rotation)ᴴ else 1) := by
  rw [readWord,run_append,Matrix.mul_assoc,OpeningNativeControl.initialized,
    ← Matrix.mul_assoc,mixer_columns,run_backward]

@[simp] theorem selector {q : ℕ} (b : Bool) (a : Fin (2^q)) :
    (basis (q+2)).symm (encoding b a) (enableWire q) = b := by
  obtain ⟨x,rfl⟩ := (basis q).surjective a
  simp

private theorem rails_disjoint (q : ℕ) : E[q,false]ᴴ * E[q,true] = 0 := by
  apply ResponseReflection.disjoint
  intro a b h
  have bad := congrArg (fun i => (basis (q+2)).symm i (enableWire q)) h
  simp only [selector,Bool.false_eq_true] at bad

/-- Acceptance in the zero rail is the coherent sum of the first arm
and the counter-rotated second arm, with the literal Hadamard amplitudes. -/
theorem read_lower {q d : ℕ} (rotation : Word q) (A B : Matrix (Fin (2^q)) (Fin d) ℂ) :
    E[q,false]ᴴ * (run (readWord rotation) * (E[q,false] * A + E[q,true] * B)) =
      hMatrix false false • A + hMatrix false true • ((run rotation)ᴴ * B) := by
  rw [Matrix.mul_add,← Matrix.mul_assoc (run _) E[q,false],read_columns rotation false,
    ← Matrix.mul_assoc (run _) E[q,true],read_columns rotation true]
  simp only [ite_false,ite_true,Bool.false_eq_true,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.mul_smul]
  simp only [← Matrix.mul_assoc E[q,false]ᴴ,
    OwfCommit.NativeResponseSectors.insert_gram,rails_disjoint,Matrix.one_mul,Matrix.zero_mul,
    smul_zero,add_zero]

end
end OwfCommit.OpeningTerminalRail
