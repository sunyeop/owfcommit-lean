import OwfCommit.Extraction.CHV.QueryExecution
import OwfCommit.Circuits.Realization.MeasuredGateError

/-! CHV may query the sender on a nonblank register. Its row unitary is a
reflection on the full shared space. A preparation word for its initialized
Kraus columns and a blank exchange suffice to implement that reflection. -/
namespace OwfCommit.CHVQueryReflection
open ClassicalInteraction Matrix NativeSenderOpening RewindCircuit SimulatorCost
open HeavyParentInstrument CHVQueryExecution
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

open private OwfCommit.CHVQueryExecution.includeBasis OwfCommit.CHVQueryExecution.extendGate
  from OwfCommit.Extraction.CHV.QueryExecution

variable {Y Q : Type} [Fintype Y] {d : ℕ} (P : Y → Program (Option (Bool × Q)) d)

def columns (y : Y) : Matrix (Sender P) (Fin d) ℂ :=
  OwfCommit.CHVQueryExecution.includeBasis (place P y) * InstrumentDilation.embed (P y).instrument

/-- The row reflection is fixed on all sectors, including paths tagged by
another row and initialized states entangled with the retained memory. -/
theorem gate_eq (y : Y) : gate P y =
    1 - (origin P - columns P y) * (origin P - columns P y)ᴴ := by
  let E := OwfCommit.CHVQueryExecution.includeBasis (place P y)
  let J := InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank (P y).instrument)
  let B := InstrumentDilation.embed (P y).instrument
  change E * (1 - (J-B)*(J-B)ᴴ) * Eᴴ + (1 - E * Eᴴ) = _
  have start : E * J = origin P := place_blank P y
  change _ = 1 - (origin P - E * B) * (origin P - E * B)ᴴ
  rw [← start,← Matrix.mul_sub, Matrix.conjTranspose_mul, Matrix.mul_sub E 1,Matrix.mul_one,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

theorem gate_hermitian (y : Y) : (gate P y)ᴴ = gate P y := by
  rw [gate_eq]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem controlled_hermitian : (controlledGate P)ᴴ = controlledGate P := by
  rw [controlledGate,Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext (gate_hermitian P))

/-- A single comparison suffices on the fresh input columns of the row.
The other physical sectors of the prepared word can act arbitrarily. -/
theorem implemented {w : ℕ} (y : Y) (E : Matrix (Fin w) (Sender P) ℂ) (isometry : Eᴴ * E = 1)
    (U : Matrix.unitaryGroup (Fin w) ℂ) (S : Matrix (Fin w) (Fin d) ℂ)
    (fixes : U.val * (E * origin P) = E * origin P) (prepared : U.val * S = E * columns P y) :
    (U.val * ResponseReflection.matrix (E * origin P) S * U.valᴴ) * E = E * gate P y := by
  rw [← ResponseReflection.transport,fixes,prepared,gate_eq,ResponseReflection.matrix]
  rw [← Matrix.mul_sub,Matrix.conjTranspose_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub E 1,Matrix.mul_one]
  simp only [Matrix.mul_assoc,isometry,Matrix.mul_one]

/-- Reverse the actual row preparation, exchange the two blank coordinate
families, then run the preparation. Both calls use the same word. -/
def word {G : GateSet} {w : ℕ} (prepare exchange : List (Step G w)) :=
  backward prepare ++ exchange ++ prepare

theorem word_length {G : GateSet} {w : ℕ} (prepare exchange : List (Step G w)) :
    (word prepare exchange).length = 2*prepare.length + exchange.length := by
  simp [word,backward]
  omega

theorem word_intertwines {G : GateSet} {w : ℕ} (y : Y) (E : Matrix (Fin w) (Sender P) ℂ)
    (isometry : Eᴴ * E = 1) (S : Matrix (Fin w) (Fin d) ℂ) (prepare exchange : List (Step G w))
    (fixes : run prepare * (E * origin P) = E * origin P)
    (prepared : run prepare * S = E * columns P y)
    (exchanges : run exchange = ResponseReflection.matrix (E * origin P) S) :
    run (word prepare exchange) * E = E * gate P y := by
  rw [word,run_append,run_append,run_backward,exchanges]
  simpa only [MeasuredGateError.wordUnitary,Matrix.mul_assoc] using
    implemented P y E isometry (MeasuredGateError.wordUnitary prepare) S fixes prepared

end
end OwfCommit.CHVQueryReflection
