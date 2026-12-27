import OwfCommit.Extraction.CHV.WireOracle
import OwfCommit.Extraction.CHV.InstrumentReflection

/-! A coherent query can contain a superposition of receiver rows.
Use one controlled unitary for every row and its adjoint for rewinding.
The workspace of an individual reply may depend on the row. -/
namespace OwfCommit.CHVCoherentRow

open Matrix NativeSenderOpening HeavyParentInstrument RewindCircuit
open scoped Classical Kronecker
noncomputable section

variable {Y Z : Type} [Fintype Y] [DecidableEq Y] {d : ℕ} (P : Y → Program Z d)

abbrev Space := Σ y : Y, Fin (d * InstrumentDilation.workspace (P y).instrument)
abbrev Input (_P : Y → Program Z d) := Σ _y : Y, Fin d

/-- Keep the query register as a coherent control. -/
def oracle : Matrix.unitaryGroup (Space P) ℂ := by
  let U := fun y => (CHVInstrumentReflection.gate (P y).instrument :
    Operator (d * InstrumentDilation.workspace (P y).instrument))
  refine ⟨blockDiagonal' U, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
  simp only [U, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self]
  exact blockDiagonal'_one

/-- Initialize only each query's designated private workspace.
The query register itself is left intact. -/
def blank : Matrix (Space P) (Input P) ℂ :=
  blockDiagonal' fun y => InstrumentDilation.zeroEmbedding d (InstrumentDilation.blank (P y).instrument)

def forwards : Matrix (Space P) (Input P) ℂ :=
  blockDiagonal' fun y => InstrumentDilation.embed (P y).instrument

theorem initialized : (oracle P : Matrix (Space P) (Space P) ℂ) * blank P = forwards P := by
  dsimp only [oracle,blank,forwards]
  rw [← blockDiagonal'_mul]
  simp only [CHVInstrumentReflection.initialized]

theorem reverse_initialized : (oracle P : Matrix (Space P) (Space P) ℂ)ᴴ * forwards P = blank P := by
  rw [← initialized, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]

private theorem block_left {A B : Y → Type} [∀ y, Fintype (B y)]
    {L : Type} (U : ∀ y, Matrix (A y) (B y) ℂ) (M : Matrix (Σ y, B y) L ℂ)
    (y : Y) (a : A y) (l : L) :
    (blockDiagonal' U * M) ⟨y,a⟩ l = ∑ b, U y a b * M ⟨y,b⟩ l := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single y]
  · simp only [blockDiagonal'_apply_eq]
  · intro z _ ne
    simp only [blockDiagonal'_apply_ne U _ _ ne.symm, zero_mul, Finset.sum_const_zero]
  · simp

private theorem block_right {A B : Y → Type} [∀ y, Fintype (B y)]
    {L : Type} (M : Matrix L (Σ y, B y) ℂ) (U : ∀ y, Matrix (B y) (A y) ℂ)
    (z : Y) (b : A z) (l : L) :
    (M * blockDiagonal' U) l ⟨z,b⟩ = ∑ a, M l ⟨z,a⟩ * U z a b := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single z]
  · simp only [blockDiagonal'_apply_eq]
  · intro y _ ne
    simp only [blockDiagonal'_apply_ne U _ _ ne, mul_zero, Finset.sum_const_zero]
  · simp

/-- A cross term between two different queries survives. The two
sides are acted on by the corresponding native Kraus embeddings. -/
theorem query_block (ρ : Matrix (Input P) (Input P) ℂ) (y z : Y) :
    (forwards P * ρ * (forwards P)ᴴ).submatrix (Sigma.mk y) (Sigma.mk z) =
      InstrumentDilation.embed (P y).instrument *
        ρ.submatrix (Sigma.mk y) (Sigma.mk z) * (InstrumentDilation.embed (P z).instrument)ᴴ := by
  unfold forwards
  rw [blockDiagonal'_conjTranspose]
  ext a b : 1
  rw [Matrix.submatrix_apply, block_right]
  simp_rw [block_left]
  rfl

/-- Rewinding restores all query coherences, including those entangled
with an arbitrary reference. No blank-workspace assumption is required. -/
theorem rewind {r : ℕ} (ρ : Matrix (Space P × Fin r) (Space P × Fin r) ℂ) :
    let U := (oracle P : Matrix (Space P) (Space P) ℂ) ⊗ₖ (1 : Operator r)
    Uᴴ * (U * ρ * Uᴴ) * U = ρ := by
  dsimp only
  let U := (oracle P : Matrix (Space P) (Space P) ℂ) ⊗ₖ (1 : Operator r)
  have gram : Uᴴ * U = 1 := by
    rw [show U = _ from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]
  change Uᴴ * (U * ρ * Uᴴ) * U = ρ
  calc
    _ = (Uᴴ * U) * ρ * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [gram,Matrix.one_mul,Matrix.mul_one]

variable (C : Circuit) (live : Transcript → Bool)

/-- The controlled reply to a triangular IH row, for every suffix in
superposition. Both native sends and their abort paths are included. -/
abbrev rowProgram (offset pos width : ℕ) (q : CHVWireOracle.Coordinate C) (row : Bits width) :=
  CHVWireOracle.bit C live offset pos q (InteractiveHashing.encodeRow pos row)

def rowOracle (offset pos width : ℕ) (q : CHVWireOracle.Coordinate C) :
    Matrix.unitaryGroup (Space (rowProgram C live offset pos width q)) ℂ :=
  oracle (rowProgram C live offset pos width q)

theorem row_initialized (offset pos width : ℕ) (q : CHVWireOracle.Coordinate C) :
    let R := rowProgram C live offset pos width q
    (rowOracle C live offset pos width q : Matrix (Space R) (Space R) ℂ) * blank R = forwards R :=
  initialized _

/-- Previous finite public histories and the next triangular row may both
be coherent. The native control is read only through the supplied history. -/
abbrev historyProgram {H : Type} (offset pos width : ℕ) (q : H → CHVWireOracle.Coordinate C)
    (query : H × Bits width) := rowProgram C live offset pos width (q query.1) query.2

def historyOracle {H : Type} [Fintype H] [DecidableEq H] (offset pos width : ℕ)
    (q : H → CHVWireOracle.Coordinate C) :
    Matrix.unitaryGroup (Space (historyProgram C live offset pos width q)) ℂ :=
  oracle _

theorem history_initialized {H : Type} [Fintype H] [DecidableEq H] (offset pos width : ℕ)
    (q : H → CHVWireOracle.Coordinate C) :
    let R := historyProgram C live offset pos width q
    (historyOracle C live offset pos width q : Matrix (Space R) (Space R) ℂ) * blank R = forwards R :=
  initialized _

end
end OwfCommit.CHVCoherentRow
