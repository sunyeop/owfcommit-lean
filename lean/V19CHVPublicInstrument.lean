import V19CHVPublicResponse
import V19CHVPaddedRead

/-! The binary CHV program queries only the public transcript and the
current row. On a routed sector its Record agrees with the original
full-space Record, including the residual abort operator. -/
namespace OwfCommit.V19CHVPublicInstrument

open ClassicalInteraction Matrix V19HeavyParentInstrument V19CHVGlobalPadding
open V19CHVHistoryRouter
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open private OwfCommit.V19CHVPaddedRead.coords OwfCommit.V19CHVPaddedRead.represent
  OwfCommit.V19CHVPaddedRead.represent_add OwfCommit.V19CHVPaddedRead.represent_mul
  OwfCommit.V19CHVPaddedRead.represent_star OwfCommit.V19CHVPaddedRead.represent_one
  OwfCommit.V19CHVPaddedRead.success OwfCommit.V19CHVPaddedRead.success_adjoint
  OwfCommit.V19CHVPaddedRead.residual OwfCommit.V19CHVPaddedRead.residual_psd from V19CHVPaddedRead
open private OwfCommit.V19CHVIdealStrategy.fineEffect from V19CHVIdealStrategy
open private OwfCommit.V19HeavyOpeningMap.submatrix_sum from V19HeavyOpeningMap

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "G₀" => Global P r k p q
local notation "dim₀" => Fintype.card (Global P r k p q)
local notation "axes" => OwfCommit.V19CHVPaddedRead.coords P (r := r) (k := k) (p := p) (q := q)
local notation "repr" => OwfCommit.V19CHVPaddedRead.represent P (r := r) (k := k) (p := p) (q := q)
local notation "U₀" => publicGate P (r := r) (k := k) (p := p) (q := q)
local notation "B₀" => V19CHVPublicResponse.read P (r := r) (k := k) (p := p) (q := q)

private theorem rowGram (history : Transcript) (row : Message) (b : Bool) :
    (B₀ history b * U₀ history row)ᴴ * (B₀ history b * U₀ history row) =
      V19CHVPublicResponse.effect P history row b := by
  rw [V19CHVPublicResponse.effect, Matrix.conjTranspose_mul,
    Matrix.mul_assoc (U₀ history row)ᴴ, ← Matrix.mul_assoc (B₀ history b)ᴴ,
    V19CHVPublicResponse.projective, Matrix.mul_assoc]

/-- Run the history-controlled gate for the given public row and read its
binary response. The private route is resolved coherently inside the gate. -/
def instrument (history : Transcript) (row : Message) : Instrument Bool dim₀ where
  rank _ := 1
  kraus b _ := repr (B₀ history b * U₀ history row)
  complete := by
    simp only [Fintype.sum_unique, ← OwfCommit.V19CHVPaddedRead.represent_star, ← OwfCommit.V19CHVPaddedRead.represent_mul, rowGram]
    rw [Fintype.sum_bool, ← OwfCommit.V19CHVPaddedRead.represent_add]
    simp only [V19CHVPublicResponse.effect]
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_comm (B₀ history true),
      V19CHVPublicResponse.complete, Matrix.mul_one, publicGate_gram, OwfCommit.V19CHVPaddedRead.represent_one]

/-- Encode a fresh triangular row into the message queried by the public
oracle. Only its response bit is exposed to the CHV program. -/
def rows {w : ℕ} (history : Transcript) (pos : ℕ) (row : Bits w) :
    Program (Option (Bool × Unit)) dim₀ where
  Path := Bool
  pathFintype := inferInstance
  instrument := instrument P history (InteractiveHashing.encodeRow pos row)
  report b := some (b, ())

local notation "R₀" => rows P (r := r) (k := k) (p := p) (q := q)

theorem effect_exact {w : ℕ} (history : Transcript) (pos : ℕ) (h : Bits w) (b : Bool) :
    V19CHVIdealStrategy.effect (R₀ history pos) h b =
      repr (V19CHVPublicResponse.effect P history (InteractiveHashing.encodeRow pos h) b) := by
  have bit (a : Bool) : V19CHVIdealStrategy.bit (R₀ history pos) h a = a := rfl
  have gram (a : Bool) : OwfCommit.V19CHVIdealStrategy.fineEffect (R₀ history pos) h a =
      repr (V19CHVPublicResponse.effect P history (InteractiveHashing.encodeRow pos h) a) := by
    change (∑ _ : Fin 1, (repr (B₀ history a * U₀ history (InteractiveHashing.encodeRow pos h)))ᴴ *
      repr (B₀ history a * U₀ history (InteractiveHashing.encodeRow pos h))) = _
    rw [Fintype.sum_unique, ← OwfCommit.V19CHVPaddedRead.represent_star, ← OwfCommit.V19CHVPaddedRead.represent_mul, rowGram]
  unfold V19CHVIdealStrategy.effect
  change (∑ a : Bool, if V19CHVIdealStrategy.bit (R₀ history pos) h a = b then
    OwfCommit.V19CHVIdealStrategy.fineEffect (R₀ history pos) h a else 0) = _
  simp only [bit, gram, Fintype.sum_bool]
  cases b <;> simp

theorem gram_exact {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1)) :
    V19CHVIdealStrategy.coinGram (R₀ history pos) η y =
      repr (V19CHVPublicResponse.gram P history pos η y) := by
  simp only [V19CHVIdealStrategy.coinGram, V19CHVIdealStrategy.meanEffect,
    V19CHVPublicResponse.gram, effect_exact]
  let A (h : Bits w) := V19CHVPublicResponse.effect P history (InteractiveHashing.encodeRow pos h)
    (V19CHVIdealStrategy.want y h) (r := r) (k := k) (p := p) (q := q)
  have finiteSum : (∑ h, repr (A h)) = repr (∑ h, A h) :=
    (OwfCommit.V19HeavyOpeningMap.submatrix_sum A axes axes).symm
  rw [finiteSum, OwfCommit.V19CHVPaddedRead.represent_add]
  congr 1
  rw [← OwfCommit.V19CHVPaddedRead.represent_one]
  rfl

/-- The absolute pivot is recovered from the number of public exchanges. -/
abbrev publicRows {w : ℕ} (history : Transcript) (row : Bits w) :
    Program (Option (Bool × Unit)) dim₀ :=
  R₀ history (p + history.length) row

/-- The actual CHV Record of the binary oracle at the public history. -/
abbrev record {w : ℕ} (history : Transcript) (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2) :
    Program (Option (Bits (w+1))) dim₀ :=
  V19CHVIdealStrategy.record (publicRows P history) η ηpos ηupper

section Sector

variable (bank : Bank (Slot P r k p q)) (walk : Walk P r k p q)
  (encoded : Encoded P bank (Context.initial P) walk)

local notation "node₀" => visited P walk
local notation "location₀" => location P r k p q (visited P walk)
local notation "rows₀" => V19CHVFullSpaceNode.rows (nodeRows P (visited P walk))
local notation "public₀" => rows P (r := r) (k := k) (p := p) (q := q)
  (w := (location P r k p q (visited P walk)).width) (transcript P walk) (location P r k p q (visited P walk)).pos
local notation "E₀" => V19CHVPaddedRead.insertion P (visited P walk) (fun t => bank t.1)

/-- Both row coordinates are determined by the public history and the
initial schedule parameters. -/
theorem routed_coordinates :
    (location₀).pos = p + (transcript P walk).length ∧
      (location₀).width + 1 = k + r - (transcript P walk).length := by
  rw [transcript_length]
  obtain ⟨pivot, width, _⟩ := visited_site P walk
  exact ⟨pivot, by omega⟩

include encoded in
theorem row_kraus_injection (h : Bits (location₀).width) (b : Bool) (i : Fin 1) :
    (publicRows P (transcript P walk) h).instrument.kraus b i * E₀ = E₀ *
      (V19CHVFullSpaceNode.binaryProjector (nodeRows P node₀) b * V19CHVFullSpaceNode.gate (nodeRows P node₀) h) := by
  unfold publicRows
  rw [← (routed_coordinates P walk).1]
  let E := nativeInjection P r k p q node₀ (fun t => bank t.1)
  have gateLaw : U₀ (transcript P walk) (InteractiveHashing.encodeRow (location₀).pos h) * E =
      E * V19CHVFullSpaceNode.gate (nodeRows P node₀) h :=
    publicGate_native_injection P bank walk encoded h
  have readLaw : B₀ (transcript P walk) b * E = E * V19CHVFullSpaceNode.binaryProjector (nodeRows P node₀) b :=
    V19CHVPublicResponse.read_injection P bank walk encoded b
  have raw : (B₀ (transcript P walk) b * U₀ (transcript P walk) (InteractiveHashing.encodeRow (location₀).pos h)) * E =
      E * (V19CHVFullSpaceNode.binaryProjector (nodeRows P node₀) b * V19CHVFullSpaceNode.gate (nodeRows P node₀) h) := by
    rw [Matrix.mul_assoc, gateLaw, ← Matrix.mul_assoc, readLaw, Matrix.mul_assoc]
  have reindexed := congrArg (fun A => A.submatrix axes id) raw
  rw [← Matrix.submatrix_mul_equiv _ _ axes axes id,
    ← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) id] at reindexed
  exact reindexed

include encoded in
theorem gram_injection (η : ℝ) (y : Bits ((location₀).width+1)) :
    V19CHVIdealStrategy.coinGram public₀ η y * E₀ =
      E₀ * V19CHVIdealStrategy.coinGram rows₀ η y := by
  rw [gram_exact]
  have reindexed := congrArg (fun A => A.submatrix axes id)
    (V19CHVPublicResponse.gram_injection P bank walk encoded η y)
  rw [← Matrix.submatrix_mul_equiv _ _ axes axes id,
    ← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) id] at reindexed
  exact reindexed

variable (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)
include encoded ηpos ηupper in
private theorem success_injection (y : Bits ((location₀).width+1)) :
    OwfCommit.V19CHVPaddedRead.success public₀ η y * E₀ = E₀ * OwfCommit.V19CHVPaddedRead.success rows₀ η y := by
  have sqrt :
      CFC.sqrt ((2:ℝ) • V19CHVIdealStrategy.coinGram public₀ η y) * E₀ =
        E₀ * CFC.sqrt ((2:ℝ) • V19CHVIdealStrategy.coinGram rows₀ η y) := by
    apply V19CHVBlockwise.sqrt_intertwine
      ((V19CHVIdealStrategy.coinGram_posDef public₀ η ηpos ηupper y).posSemidef.smul (by norm_num))
      ((V19CHVIdealStrategy.coinGram_posDef rows₀ η ηpos ηupper y).posSemidef.smul (by norm_num))
    rw [Matrix.smul_mul, Matrix.mul_smul, gram_injection P bank walk encoded η y]
  unfold OwfCommit.V19CHVPaddedRead.success V19CHVIdealStrategy.recordSuccess
  rw [← V19CHVIdealStrategy.doubledGram public₀, ← V19CHVIdealStrategy.doubledGram rows₀,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, sqrt]

include encoded ηpos ηupper in
private theorem residual_injection :
    OwfCommit.V19CHVPaddedRead.residual public₀ η * E₀ = E₀ * OwfCommit.V19CHVPaddedRead.residual rows₀ η := by
  unfold OwfCommit.V19CHVPaddedRead.residual
  simp only [OwfCommit.V19CHVPaddedRead.success_adjoint, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.sum_mul, Matrix.mul_sum]
  have square (y : Bits ((location₀).width+1)) :
      OwfCommit.V19CHVPaddedRead.success public₀ η y * OwfCommit.V19CHVPaddedRead.success public₀ η y * E₀ = E₀ * (OwfCommit.V19CHVPaddedRead.success rows₀ η y * OwfCommit.V19CHVPaddedRead.success rows₀ η y) := by
    rw [Matrix.mul_assoc, success_injection P bank walk encoded η ηpos ηupper y, ← Matrix.mul_assoc,
      success_injection P bank walk encoded η ηpos ηupper y, Matrix.mul_assoc]
  simp_rw [square]

include encoded in
/-- Both the successful Record labels and the residual abort intertwine
with the original native full-space Record on the same routed sector. -/
theorem record_injection (label : Option (Bits ((location₀).width+1))) (i : Fin 1) :
    (record P (transcript P walk) η ηpos ηupper).instrument.kraus label i * E₀ =
      E₀ * (V19CHVFullSpaceNode.record (nodeRows P node₀) η ηpos ηupper).instrument.kraus label i := by
  unfold record publicRows
  rw [← (routed_coordinates P walk).1]
  cases label with
  | some y => exact success_injection P bank walk encoded η ηpos ηupper y
  | none =>
    exact V19CHVBlockwise.sqrt_intertwine
      (OwfCommit.V19CHVPaddedRead.residual_psd public₀ η ηpos ηupper) (OwfCommit.V19CHVPaddedRead.residual_psd rows₀ η ηpos ηupper)
      (residual_injection P bank walk encoded η ηpos ηupper)

end Sector
end
end OwfCommit.V19CHVPublicInstrument
