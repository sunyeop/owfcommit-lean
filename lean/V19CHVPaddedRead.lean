import V19CHVBlockwise

/-! Exhaustive CHV binary read on the fixed padded bank. Padding is assigned
to the false result. Rewind and every Record outcome agree with the native
workspace operator on each fixed spectator sector. -/
namespace OwfCommit.V19CHVPaddedRead

open ClassicalInteraction Matrix V19CHVGlobalPadding V19HeavyParentInstrument
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section

attribute [local instance] V19CHVGlobalPadding.nodeFintype
open private OwfCommit.V19CHVGlobalPadding.inputBlock from V19CHVGlobalPadding
open private OwfCommit.V19CHVQueryExecution.include_isometry from V19CHVQueryExecution
open private OwfCommit.V19CHVIdealStrategy.fineEffect from V19CHVIdealStrategy

variable {memory : ℕ} {Q : Type}
  (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) memory)
  {r k p : ℕ} {q : Q} (node : Node P r k p q)

private abbrev width := (location P r k p q node).width
private abbrev Y := Bits (width P node + 1)
local notation "G₀" => Global P r k p q
local notation "d₀" => Fintype.card (Global P r k p q)
private abbrev L := V19CHVFullSpaceNode.dim (nodeRows P node)
private abbrev Native := V19CHVFullSpaceNode.rows (nodeRows P node)
private abbrev T := V19CHVFullSpaceNode.binaryProjector (nodeRows P node)
private abbrev U := nativeGate P r k p q node

/-- The true outcome is the original native projector extended by zero.
Its complement includes all unused active coordinates. -/
def binaryRead : Bool → Matrix G₀ G₀ ℂ
  | true => V19CHVBlockwise.paddedRead P node (T P node true)
  | false => 1 - V19CHVBlockwise.paddedRead P node (T P node true)

private theorem native_psd (b : Bool) : (T P node b).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  split <;> norm_num

private theorem native_complement : (1 : Operator (L P node)) - T P node true = T P node false := by
  unfold T V19CHVFullSpaceNode.binaryProjector
  ext i j : 1
  by_cases same : i = j
  · subst j
    cases value : V19CHVFullSpaceNode.binary (nodeRows P node)
      ((V19CHVFullSpaceNode.layout (nodeRows P node)).symm i).2 <;>
      simp [Matrix.sub_apply,value]
  · simp [Matrix.sub_apply,Matrix.one_apply_ne same,Matrix.diagonal_apply_ne _ same]

theorem binaryRead_complete : binaryRead P node false + binaryRead P node true = 1 := by
  simp [binaryRead]

theorem binaryRead_adjoint (b : Bool) : (binaryRead P node b)ᴴ = binaryRead P node b := by
  have trueHermitian : (binaryRead P node true)ᴴ = binaryRead P node true :=
    (V19CHVBlockwise.paddedRead_psd P node (T P node true) (native_psd P node true)).isHermitian
  cases b
  · change (1-binaryRead P node true)ᴴ = 1 - binaryRead P node true
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,trueHermitian]
  · exact trueHermitian

theorem binaryRead_idempotent (b : Bool) : binaryRead P node b * binaryRead P node b = binaryRead P node b := by
  have trueIdempotent : binaryRead P node true * binaryRead P node true = binaryRead P node true := by
    let E := OwfCommit.V19CHVGlobalPadding.inputBlock P r k p q node
    let A := T P node true
    have iso : Eᴴ * E = 1 :=
      OwfCommit.V19CHVQueryExecution.include_isometry (activeEmbedding P r k p q node)
    change lift _ _ (E * A * Eᴴ) * lift _ _ (E * A * Eᴴ) = lift _ _ (E * A * Eᴴ)
    rw [← lift_mul]
    apply congrArg (lift (Slot P r k p q) (depth P node))
    calc
      _ = E * A * (Eᴴ * E) * A * Eᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso,Matrix.mul_one,Matrix.mul_assoc E,V19CHVFullSpaceNode.binary_idempotent]
  cases b
  · let A := binaryRead P node true
    change (1-A)*(1-A) = 1-A
    calc
      _ = 1-A+(A*A-A) := by noncomm_ring
      _ = _ := by rw [show A*A = A from trueIdempotent,sub_self,add_zero]
  · exact trueIdempotent

variable (rest : Rest (Slot P r k p q) (depth P node))

theorem binaryRead_injection (b : Bool) :
    binaryRead P node b * nativeInjection P r k p q node rest =
      nativeInjection P r k p q node rest * T P node b := by
  have yes := V19CHVBlockwise.paddedRead_injection P node rest (T P node true)
  cases b
  · let E := nativeInjection P r k p q node rest
    change (1-V19CHVBlockwise.paddedRead P node (T P node true))*E = E*T P node false
    rw [Matrix.sub_mul,Matrix.one_mul,show V19CHVBlockwise.paddedRead P node (T P node true)*E = _ from yes,
      ← native_complement P node,Matrix.mul_sub,Matrix.mul_one]
  · exact yes

private def coords : Fin d₀ ≃ G₀ :=
  (Fintype.equivFin _).symm

local notation "axes" => coords P (r := r) (k := k) (p := p) (q := q)

private def represent (A : Matrix G₀ G₀ ℂ) : Operator d₀ := A.submatrix axes axes

local notation "repr" => represent P (r := r) (k := k) (p := p) (q := q)

private theorem represent_mul (A B : Matrix G₀ G₀ ℂ) :
    repr (A*B) = repr A * repr B :=
  (Matrix.submatrix_mul_equiv _ _ axes axes axes).symm

private theorem represent_star (A : Matrix G₀ G₀ ℂ) : repr Aᴴ = (repr A)ᴴ := rfl

private theorem represent_add (A B : Matrix G₀ G₀ ℂ) : repr (A+B) = repr A + repr B := rfl

private theorem represent_one : repr (1 : Matrix G₀ G₀ ℂ) = 1 :=
  Matrix.submatrix_one_equiv axes

/-- The padded binary measurement runs the original padded native gate
before it reads the two exhaustive projection outcomes. -/
def instrument (row : Bits (width P node)) : Instrument Bool d₀ where
  rank _ := 1
  kraus b _ := repr (binaryRead P node b * U P node row)
  complete := by
    simp only [Fintype.sum_unique,← represent_star,← represent_mul,Matrix.conjTranspose_mul]
    have gram (b : Bool) :
        (U P node row)ᴴ * (binaryRead P node b)ᴴ * (binaryRead P node b * U P node row) =
          (U P node row)ᴴ * binaryRead P node b * U P node row := by
      rw [binaryRead_adjoint]
      calc
        _ = (U P node row)ᴴ * (binaryRead P node b * binaryRead P node b) * U P node row := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [binaryRead_idempotent]
    simp_rw [gram]
    rw [Fintype.sum_bool,← represent_add,← Matrix.add_mul,← Matrix.mul_add,
      add_comm (binaryRead P node true),binaryRead_complete,Matrix.mul_one,nativeGate_gram,represent_one]

def rows (row : Bits (width P node)) : Program (Option (Bool × Unit)) d₀ where
  Path := Bool
  pathFintype := inferInstance
  instrument := instrument P node row
  report b := some (b,())

/-- Insert the complete native workspace in one fixed spectator
configuration, in the finite indices used by the binary instrument. -/
def insertion : Matrix (Fin d₀) (Fin (L P node)) ℂ :=
  (nativeInjection P r k p q node rest).submatrix axes id

theorem effect_exact (row : Bits (width P node)) (b : Bool) :
    V19CHVIdealStrategy.effect (rows P node) row b =
      repr ((U P node row)ᴴ * binaryRead P node b * U P node row) := by
  have bit (a : Bool) : V19CHVIdealStrategy.bit (rows P node) row a = a := rfl
  have gram (a : Bool) : OwfCommit.V19CHVIdealStrategy.fineEffect (rows P node) row a =
      repr ((U P node row)ᴴ * binaryRead P node a * U P node row) := by
    change (∑ _ : Fin 1, (repr (binaryRead P node a * U P node row))ᴴ *
      repr (binaryRead P node a * U P node row)) = _
    rw [Fintype.sum_unique,← represent_star,← represent_mul,Matrix.conjTranspose_mul,binaryRead_adjoint]
    congr 1
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (binaryRead P node a),binaryRead_idempotent,Matrix.mul_assoc]
  unfold V19CHVIdealStrategy.effect
  change (∑ a : Bool, if V19CHVIdealStrategy.bit (rows P node) row a = b then
    OwfCommit.V19CHVIdealStrategy.fineEffect (rows P node) row a else 0) = _
  simp only [bit,gram,Fintype.sum_bool]
  cases b <;> simp

theorem effect_injection (row : Bits (width P node)) (b : Bool) :
    V19CHVIdealStrategy.effect (rows P node) row b * insertion P node rest =
      insertion P node rest * V19CHVIdealStrategy.effect (Native P node) row b := by
  rw [effect_exact,V19CHVFullSpaceNode.effect_full]
  have h := V19CHVBlockwise.nativeGate_effect_injection P node row rest
    (binaryRead P node b) (T P node b) (binaryRead_injection P node rest b)
  have reindexed := congrArg (fun A => A.submatrix axes id) h
  rw [← Matrix.submatrix_mul_equiv _ _ axes axes id,
    ← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) id] at reindexed
  exact reindexed

/-- The regularized Gram uses the same average over all public row words
as the native CHV Rewind. -/
def gram (η : ℝ) (y : Y P node) : Operator d₀ :=
  V19CHVIdealStrategy.coinGram (rows P node) η y

theorem gram_average (η : ℝ) (y : Y P node) :
    gram P node η y = η • 1 + (1-2*η) •
      ((Fintype.card (Bits (width P node)) : ℝ)⁻¹ • ∑ row : Bits (width P node),
        repr ((U P node row)ᴴ * binaryRead P node (V19CHVIdealStrategy.want y row) * U P node row)) := by
  simp only [gram,V19CHVIdealStrategy.coinGram,V19CHVIdealStrategy.meanEffect,effect_exact]

theorem gram_injection (η : ℝ) (y : Y P node) :
    gram P node η y * insertion P node rest =
      insertion P node rest * V19CHVIdealStrategy.coinGram (Native P node) η y := by
  simp only [gram,V19CHVIdealStrategy.coinGram,V19CHVIdealStrategy.meanEffect,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.sum_mul,Matrix.mul_sum,effect_injection]

theorem sqrt_gram_injection (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Y P node) :
    CFC.sqrt (gram P node η y) * insertion P node rest =
      insertion P node rest * CFC.sqrt (V19CHVIdealStrategy.coinGram (Native P node) η y) :=
  V19CHVBlockwise.sqrt_intertwine
    (V19CHVIdealStrategy.coinGram_posDef (rows P node) η ηpos ηupper y).posSemidef
    (V19CHVIdealStrategy.coinGram_posDef (Native P node) η ηpos ηupper y).posSemidef
    (gram_injection P node rest η y)

theorem inverseSqrt_gram_injection (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Y P node) :
    (CFC.sqrt (gram P node η y))⁻¹ * insertion P node rest =
      insertion P node rest * (CFC.sqrt (V19CHVIdealStrategy.coinGram (Native P node) η y))⁻¹ :=
  V19CHVBlockwise.inverseSqrt_intertwine
    (V19CHVIdealStrategy.coinGram_posDef (rows P node) η ηpos ηupper y)
    (V19CHVIdealStrategy.coinGram_posDef (Native P node) η ηpos ηupper y)
    (gram_injection P node rest η y)

private theorem sqrt_doubled_gram_injection (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Y P node) :
    CFC.sqrt ((2:ℝ) • gram P node η y) * insertion P node rest =
      insertion P node rest * CFC.sqrt ((2:ℝ) • V19CHVIdealStrategy.coinGram (Native P node) η y) := by
  apply V19CHVBlockwise.sqrt_intertwine
    ((V19CHVIdealStrategy.coinGram_posDef (rows P node) η ηpos ηupper y).posSemidef.smul (by norm_num))
    ((V19CHVIdealStrategy.coinGram_posDef (Native P node) η ηpos ηupper y).posSemidef.smul (by norm_num))
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg ((2:ℝ) • ·) (gram_injection P node rest η y)

private abbrev success {w d : ℕ} {X : Type} (R : Bits w → Program (Option (Bool × X)) d)
    (η : ℝ) (y : Bits (w+1)) : Operator d :=
  V19CHVIdealStrategy.recordSuccess (V19CHVIdealStrategy.bias R y) (1-2*η)

private abbrev residual {w d : ℕ} {X : Type} (R : Bits w → Program (Option (Bool × X)) d)
    (η : ℝ) : Operator d := 1 - ∑ y, (success R η y)ᴴ * success R η y

theorem record_success_injection (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (y : Y P node) :
    success (rows P node) η y * insertion P node rest =
      insertion P node rest * success (Native P node) η y := by
  unfold success V19CHVIdealStrategy.recordSuccess
  rw [← V19CHVIdealStrategy.doubledGram (rows P node),← V19CHVIdealStrategy.doubledGram (Native P node)]
  change ((Real.sqrt 2)⁻¹ • (1 - CFC.sqrt ((2:ℝ) • gram P node η y))) * insertion P node rest =
    insertion P node rest * ((Real.sqrt 2)⁻¹ •
      (1 - CFC.sqrt ((2:ℝ) • V19CHVIdealStrategy.coinGram (Native P node) η y)))
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    sqrt_doubled_gram_injection P node rest η ηpos ηupper y]

private theorem success_adjoint {w d : ℕ} {X : Type} (R : Bits w → Program (Option (Bool × X)) d)
    (η : ℝ) (y : Bits (w+1)) : (success R η y)ᴴ = success R η y := by
  unfold success V19CHVIdealStrategy.recordSuccess
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    (CFC.sqrt_nonneg _).posSemidef.isHermitian]

private theorem residual_psd {w d : ℕ} {X : Type} (R : Bits w → Program (Option (Bool × X)) d)
    (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) : (residual R η).PosSemidef := by
  apply V19CHVIdealStrategy.record_residual_pos _ _ (by linarith) (by linarith) _ (V19CHVIdealStrategy.bias_parseval_le R)
  intro y
  rw [← V19CHVIdealStrategy.doubledGram]
  exact (V19CHVIdealStrategy.coinGram_posDef R η ηpos ηupper y).posSemidef.smul (by norm_num)

theorem record_residual_injection (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :
    residual (rows P node) η * insertion P node rest = insertion P node rest * residual (Native P node) η := by
  unfold residual
  simp only [success_adjoint,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.sum_mul,Matrix.mul_sum]
  have squares (y : Y P node) :
      success (rows P node) η y * success (rows P node) η y * insertion P node rest =
        insertion P node rest * (success (Native P node) η y * success (Native P node) η y) := by
    rw [Matrix.mul_assoc,record_success_injection P node rest η ηpos ηupper y,← Matrix.mul_assoc,
      record_success_injection P node rest η ηpos ηupper y,Matrix.mul_assoc]
  simp_rw [squares]

/-- The native Record instrument agrees on every output label, including
the residual square root used for abort. -/
theorem record_injection (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) (label : Option (Y P node)) (i : Fin 1) :
    (V19CHVIdealStrategy.record (rows P node) η ηpos ηupper).instrument.kraus label i * insertion P node rest =
      insertion P node rest * (V19CHVFullSpaceNode.record (nodeRows P node) η ηpos ηupper).instrument.kraus label i := by
  cases label with
  | some y => exact record_success_injection P node rest η ηpos ηupper y
  | none =>
    exact V19CHVBlockwise.sqrt_intertwine
      (residual_psd (rows P node) η ηpos ηupper) (residual_psd (Native P node) η ηpos ηupper)
      (record_residual_injection P node rest η ηpos ηupper)

end
end OwfCommit.V19CHVPaddedRead
