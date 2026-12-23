import V19CHVHistoryRouter
import V19CHVRetainedTag

/-! The response bit of the public-history oracle is read by a single
binary projective measurement on the sender's private bank. -/
namespace OwfCommit.V19CHVPublicResponse
open ClassicalInteraction Matrix V19HeavyParentInstrument V19CHVGlobalPadding V19CHVFullSpaceNode
open V19CHVHistoryRouter
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
attribute [local instance] nodeFintype
set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}
local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q

def response (history : Transcript) (bank : Bank W) : Bool :=
  match route P bank history with
  | none => false
  | some n => binary (nodeRows P n) (decodeSlot P n (bank (depth P n)))

def read (history : Transcript) (b : Bool) : Matrix G G ℂ :=
  Matrix.diagonal fun x => if response P history x.2 = b then 1 else 0

theorem complete (history : Transcript) : read P history false + read P history true = (1 : Matrix G G ℂ) := by
  ext i j : 1
  by_cases same : i = j
  · subst j
    cases value : response P history i.2 <;> simp [read,value]
  · simp [read,Matrix.diagonal_apply_ne _ same,Matrix.one_apply_ne same]

theorem projective (history : Transcript) (b : Bool) : (read P history b : Matrix G G ℂ)ᴴ * read P history b =
    read P history b := by
  unfold read
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : response P history x.2 = b <;> simp [h]

variable (bank : Bank (Slot P r k p q)) (walk : Walk P r k p q) (encoded : Encoded P bank (Context.initial P) walk)
local notation "n₀" => (visited P walk)
local notation "rows₀" => (nodeRows P (visited P walk))
local notation "u₀" => (fun t => bank t.1 : Rest (Slot P r k p q) (depth P (visited P walk)))
local notation "E₀" => (nativeInjection P r k p q (visited P walk) (fun t => bank t.1))
include encoded

private theorem bank_response (i : Fin d) (s : Workspace rows₀) :
    let actual := ((focus W (depth P n₀)).symm ((i, slotEmbedding P r k p q n₀ s),u₀)).2
    response P (transcript P walk) actual = binary rows₀ s := by
  let x := (focus W (depth P n₀)).symm ((i,slotEmbedding P r k p q n₀ s),u₀)
  have ex : focus W (depth P n₀) x = ((i,slotEmbedding P r k p q n₀ s),u₀) :=
    Equiv.apply_symm_apply _ _
  have cur : x.2 (depth P n₀) = slotEmbedding P r k p q n₀ s := congrArg (fun v => v.1.2) ex
  have past : ∀ t : Fin r, t.val < (transcript P walk).length → x.2 t = bank t := by
    intro t before
    have ne : t ≠ depth P n₀ := by
      intro same
      rw [same,visited_depth,transcript_length] at before
      exact (Nat.lt_irrefl _ before)
    exact congrArg (fun v => v.2 ⟨t,ne⟩) ex
  change response P _ x.2 = _
  rw [response,route_past P _ _ bank past,route_encoded P bank walk encoded]
  change binary rows₀ (decodeSlot P n₀ (x.2 (depth P n₀))) = _
  rw [cur]
  cases s with
  | none => rfl
  | some a => rw [decodeSlot_encoded]

open private OwfCommit.V19CHVRetainedTag.column from V19CHVRetainedTag

theorem read_injection (b : Bool) :
    read P (transcript P walk) b * E₀ = E₀ * binaryProjector rows₀ b := by
  ext x j : 1
  obtain ⟨⟨i,s⟩,rfl⟩ := (layout rows₀).surjective j
  let source := (focus W (depth P n₀)).symm ((i,slotEmbedding P r k p q n₀ s),u₀)
  have col : E₀ x (basis rows₀ i s) = if x = source then (1:ℂ) else 0 := by
    have exactCol := V19CHVRetainedTag.occupied_entry P n₀ u₀ s x i
    rw [V19CHVRetainedTag.occupied,OwfCommit.V19CHVRetainedTag.column _ _ (fun j => basis rows₀ j s)
      (by intro u v; simp [V19CHVRetainedTag.insert,basis,Equiv.symm_apply_eq])] at exactCol
    exact exactCol
  rw [read,Matrix.diagonal_mul,binaryProjector, Matrix.mul_diagonal]
  change (if response P (transcript P walk) x.2 = b then 1 else 0) * E₀ x (basis rows₀ i s) =
    E₀ x (basis rows₀ i s) * (if binary rows₀ ((layout rows₀).symm (layout rows₀ (i,s))).2 = b then 1 else 0)
  rw [col,Equiv.symm_apply_apply]
  by_cases same : x = source
  · subst x
    have hit := bank_response P bank walk encoded i s
    dsimp only at hit
    simp only [source,hit,ite_true,mul_one,one_mul]
  · simp [same]

omit encoded in
def effect (history : Transcript) (row : Message) (b : Bool) : Matrix G G ℂ :=
  let U := publicGate P history row
  Uᴴ * read P history b * U

omit encoded in
private theorem read_psd (history : Transcript) (b : Bool) : (read P (r := r) (k := k) (p := p) (q := q) history b).PosSemidef := by
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  split <;> norm_num

local notation "loc₀" => (location P r k p q (visited P walk))
theorem effect_injection (h : Bits (loc₀).width) (b : Bool) :
    effect P (transcript P walk) (InteractiveHashing.encodeRow (loc₀).pos h) b * E₀ =
      E₀ * V19CHVIdealStrategy.effect (rows rows₀) h b := by
  let U := publicGate P (r := r) (k := k) (p := p) (q := q) (transcript P walk)
      (InteractiveHashing.encodeRow (loc₀).pos h)
  let K := gate rows₀ h
  have fwd : U * E₀ = E₀ * K := publicGate_native_injection P bank walk encoded h
  have adj : Uᴴ * E₀ = E₀ * Kᴴ := by
    have gram : Uᴴ * U = 1 := publicGate_gram P _ _
    have co : K * Kᴴ = 1 := gate_cogram _ h
    calc
      _ = Uᴴ * (E₀ * K) * Kᴴ := by rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc E₀,co,Matrix.mul_one]
      _ = _ := by rw [← fwd, ← Matrix.mul_assoc Uᴴ,gram,Matrix.one_mul]
  rw [effect_full]
  let B := read P (r := r) (k := k) (p := p) (q := q) (transcript P walk) b
  change (Uᴴ * B * U) * E₀ = E₀ * (Kᴴ * binaryProjector rows₀ b * K)
  have br : B * E₀ = E₀ * binaryProjector rows₀ b := read_injection P bank walk encoded b
  calc
    _ = Uᴴ * (B * (U * E₀)) := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * ((B * E₀) * K) := by rw [fwd,Matrix.mul_assoc B]
    _ = (Uᴴ * E₀) * (binaryProjector rows₀ b * K) := by rw [br]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [adj]; simp only [Matrix.mul_assoc]

omit encoded in
def gram {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1)) : Matrix G G ℂ :=
  η • 1 + (1-2*η) • ((Fintype.card (Bits w) : ℝ)⁻¹ • ∑ h : Bits w,
    effect P history (InteractiveHashing.encodeRow pos h) (V19CHVIdealStrategy.want y h))

omit encoded in
theorem gram_pos {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (y : Bits (w+1)) : (gram P (r := r) (k := k) (p := p) (q := q) history pos η y).PosDef := by
  have base : (η • (1 : Matrix G G ℂ)).PosDef := by
    rw [← Matrix.diagonal_one,← Matrix.diagonal_smul, Matrix.posDef_diagonal_iff]
    intro i
    change (0 : ℂ) < η • (1 : ℂ)
    rw [Complex.real_smul,mul_one]
    exact_mod_cast hp
  apply base.add_posSemidef
  apply Matrix.PosSemidef.smul _ (by linarith : 0 ≤ 1-2*η)
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ (Fintype.card (Bits w) : ℝ)⁻¹)
  apply Matrix.posSemidef_sum
  intro h _
  exact (read_psd P _ _).conjTranspose_mul_mul_same _

theorem gram_injection (η : ℝ) (y : Bits ((loc₀).width+1)) :
    gram P (transcript P walk) (loc₀).pos η y * E₀ =
      E₀ * V19CHVIdealStrategy.coinGram (rows rows₀) η y := by
  simp only [gram,V19CHVIdealStrategy.coinGram,V19CHVIdealStrategy.meanEffect,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.sum_mul,Matrix.mul_sum,
    effect_injection P bank walk encoded]

theorem inverseRoot_injection (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((loc₀).width+1)) :
    (CFC.sqrt (gram P (transcript P walk) (loc₀).pos η y))⁻¹ * E₀ =
      E₀ * (CFC.sqrt (V19CHVIdealStrategy.coinGram (rows rows₀) η y))⁻¹ :=
  V19CHVBlockwise.inverseSqrt_intertwine (gram_pos P _ _ η hp hu y)
    (V19CHVIdealStrategy.coinGram_posDef _ η hp hu y) (gram_injection P bank walk encoded η y)

end
end OwfCommit.V19CHVPublicResponse

