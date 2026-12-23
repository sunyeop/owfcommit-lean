import V19CHVPublicInstrument

/-! Refining the public binary response at a completed Rewind can use
the computational basis of the current bank slot. The choice of this
basis measurement is independent of the sender's private history. -/
namespace OwfCommit.V19CHVPublicFineRead
open ClassicalInteraction Matrix V19HeavyParentInstrument V19CHVGlobalPadding V19CHVFullSpaceNode
open V19CHVHistoryRouter V19CHVPublicResponse V19CHVBranchTransport V19CHVRetainedTag
open scoped Classical ComplexOrder MatrixOrder Kronecker
noncomputable section
attribute [local instance] nodeFintype
set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}
local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q

def tagRead (a : Fin r) (word : W a) : Matrix G G ℂ :=
  Matrix.diagonal fun x => if x.2 a = word then 1 else 0

variable (bank : Bank (Slot P r k p q)) (walk : Walk P r k p q)
local notation "n₀" => (visited P walk)
local notation "L₀" => (nodeRows P (visited P walk))
local notation "loc₀" => (location P r k p q (visited P walk))
local notation "u₀" => (fun t => bank t.1 : Rest (Slot P r k p q) (depth P (visited P walk)))
local notation "E₀" => (nativeInjection P r k p q (visited P walk) (fun t => bank t.1))

open private OwfCommit.V19CHVRetainedTag.column from V19CHVRetainedTag

theorem tag_injection (s : Workspace L₀) :
    tagRead P (depth P n₀) (slotEmbedding P r k p q n₀ s) * E₀ = E₀ * select L₀ s := by
  ext x j : 1
  obtain ⟨⟨i,t⟩,rfl⟩ := (layout L₀).surjective j
  let source := (focus W (depth P n₀)).symm ((i,slotEmbedding P r k p q n₀ t),u₀)
  have col := occupied_entry P n₀ u₀ t x i
  rw [occupied,OwfCommit.V19CHVRetainedTag.column _ _ (fun j => basis L₀ j t)
    (by intro a b; simp [V19CHVRetainedTag.insert,basis,Equiv.symm_apply_eq])] at col
  rw [tagRead,Matrix.diagonal_mul,select,Matrix.mul_diagonal]
  have col' : E₀ x (layout L₀ (i,t)) = if x = source then 1 else 0 := col
  rw [Equiv.symm_apply_apply,col']
  by_cases same : x = source
  · subst x
    have eq : source.2 (depth P n₀) = slotEmbedding P r k p q n₀ t :=
      congrArg (fun v : Active (d := d) W (depth P n₀) × Rest W (depth P n₀) => v.1.2)
        ((focus W (depth P n₀)).apply_symm_apply ((i,slotEmbedding P r k p q n₀ t),u₀))
    simp only [eq,ite_true,mul_one,one_mul,Function.Embedding.apply_eq_iff_eq]
    by_cases hit : t = s <;> simp [hit]
  · simp [same]

private theorem chain {A B : Type} [Fintype A] [Fintype B] {E : Matrix A B ℂ}
    {L N : Matrix A A ℂ} {K T : Matrix B B ℂ}
    (one : L*E = E*K) (two : N*E = E*T) : (L*N)*E = E*(K*T) := by
  rw [Matrix.mul_assoc,two,← Matrix.mul_assoc,one,Matrix.mul_assoc]

open private OwfCommit.V19CHVIdealStrategy.weight OwfCommit.V19CHVIdealStrategy.count
  OwfCommit.V19CHVIdealStrategy.stepKraus from V19CHVIdealStrategy

/-- The public parameters of a refined branch are the history, current
depth and row, binary outcome, and the value in the completed slot. -/
def refined {w : ℕ} (history : Transcript) (pos : ℕ) (a : Fin r) (word : W a)
    (η : ℝ) (y : Bits (w+1)) (h : Bits w) (coin : Bool) : Matrix G G ℂ :=
  Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η coin / OwfCommit.V19CHVIdealStrategy.count w) •
    (tagRead P a word * read P history (xor (V19CHVIdealStrategy.want y h) coin) *
    publicGate P history (InteractiveHashing.encodeRow pos h) * (CFC.sqrt (gram P history pos η y))⁻¹)

variable (encoded : Encoded P bank (Context.initial P) walk)
include encoded in
theorem refined_injection (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((loc₀).width+1))
    (a : (rewind L₀ η hp hu y).Path) (i : Fin ((rewind L₀ η hp hu y).instrument.rank a)) :
    refined P (transcript P walk) (loc₀).pos (depth P n₀) (slotEmbedding P r k p q n₀ a.2.2)
      η y a.1 a.2.1 * E₀ = E₀ * (rewind L₀ η hp hu y).instrument.kraus a i := by
  let b := xor (V19CHVIdealStrategy.want y a.1) a.2.1
  have exactOp := chain (chain (chain (tag_injection P bank walk a.2.2)
    (read_injection P bank walk encoded b)) (publicGate_native_injection P bank walk encoded a.1))
    (inverseRoot_injection P bank walk encoded η hp hu y)
  let rate := Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η a.2.1 / OwfCommit.V19CHVIdealStrategy.count (loc₀).width)
  rw [refined, Matrix.smul_mul, exactOp, ← Matrix.mul_smul, V19CHVBitRefinement.fine_binary]
  change E₀ * (rate • (((if binary L₀ a.2.2 = b then select L₀ a.2.2 else 0) * gate L₀ a.1) *
    rewindNormalization L₀ η y)) = E₀ * (OwfCommit.V19CHVIdealStrategy.stepKraus (rows L₀) η y a i * rewindNormalization L₀ η y)
  unfold OwfCommit.V19CHVIdealStrategy.stepKraus
  change _ = E₀ * ((if binary L₀ a.2.2 = b then rate • (select L₀ a.2.2 * gate L₀ a.1) else 0) * _)
  split <;> simp

include encoded in
/-- On an occupied history sector the literal public gate, binary read,
Gram inverse, and computational-basis refinement leave exactly the
retained native branch, including its private tag. -/
theorem public_rewind_kept (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((loc₀).width+1))
    (a : (rewind L₀ η hp hu y).Path) {ref : ℕ} (ρ : JointOperator d ref) :
    let M := refined P (transcript P walk) (loc₀).pos (depth P n₀) (slotEmbedding P r k p q n₀ a.2.2)
      η y a.1 a.2.1
    embed (withRef ref M) (nativeInput P n₀ u₀ ρ) =
      embed (withRef ref (occupied P n₀ u₀ a.2.2))
        ((finishRow L₀ (rewind L₀ η hp hu y)).instrument.branch a ρ) := by
  let M := refined P (transcript P walk) (loc₀).pos (depth P n₀) (slotEmbedding P r k p q n₀ a.2.2)
    η y a.1 a.2.1
  let N := paddedFineRewind P n₀ η y a
  have same : M * E₀ = N * E₀ := (refined_injection P bank walk encoded η hp hu y a (0:Fin 1)).trans
    (paddedFineRewind_injection P n₀ η hp hu u₀ y a (0:Fin 1)).symm
  have equality := rewind_kept P n₀ u₀ η hp hu y a ρ
  change (∑ _ : Fin 1, embed (withRef ref N) (nativeInput P n₀ u₀ ρ)) = _ at equality
  rw [Fintype.sum_unique] at equality
  refine Eq.trans ?_ equality
  unfold nativeInput
  rw [embed_embed,embed_embed]
  simp only [withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  change embed ((M * E₀) ⊗ₖ (1:Operator ref)) _ = _
  rw [same]

open private OwfCommit.V19CHVBranchTransport.fromFinite_intertwine
  OwfCommit.V19CHVBranchTransport.fromFinite from V19CHVBranchTransport

def recordKraus {w : ℕ} (history : Transcript) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (label : Option (Bits (w+1))) : Matrix G G ℂ :=
  OwfCommit.V19CHVBranchTransport.fromFinite P
    ((V19CHVPublicInstrument.record P (r := r) (k := k) (p := p) (q := q) history η hp hu).instrument.kraus
      label (0:Fin 1))

include encoded in
theorem record_restriction (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (label : Option (Bits ((loc₀).width+1))) :
    recordKraus P (transcript P walk) η hp hu label * E₀ =
      E₀ * (record L₀ η hp hu).instrument.kraus label (0:Fin 1) :=
  OwfCommit.V19CHVBranchTransport.fromFinite_intertwine P n₀ u₀ _ _
    (V19CHVPublicInstrument.record_injection P bank walk encoded η hp hu label (0:Fin 1))

include encoded in
theorem public_switch_kept (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (z : Bits ((loc₀).width+1))
    (a : (rewind L₀ η hp hu z).Path) {ref : ℕ} (ρ : JointOperator d ref) :
    let H := transcript P walk
    let M := refined P H (p + H.length) (depth P n₀) (slotEmbedding P r k p q n₀ a.2.2) η z a.1 a.2.1
    embed (withRef ref M) (embed (withRef ref (recordKraus P H η hp hu (some z))) (nativeInput P n₀ u₀ ρ)) =
      embed (withRef ref (occupied P n₀ u₀ a.2.2))
        ((finishRow L₀ (V19CHVFullSpaceNode.switch L₀ η hp hu)).instrument.branch ⟨some z,a⟩ ρ) := by
  dsimp only
  rw [← (V19CHVPublicInstrument.routed_coordinates P walk).1]
  let M := refined P (transcript P walk) (loc₀).pos (depth P n₀) (slotEmbedding P r k p q n₀ a.2.2) η z a.1 a.2.1
  let R := recordKraus P (r := r) (k := k) (p := p) (q := q) (transcript P walk) η hp hu (some z)
  let N := paddedFineRewind P n₀ η z a
  let S := paddedRecord P n₀ η hp hu (some z) (0:Fin 1)
  have product : (M*R)*E₀ = (N*S)*E₀ :=
    (chain (refined_injection P bank walk encoded η hp hu z a (0:Fin 1)) (record_restriction P bank walk encoded η hp hu (some z))).trans
    (chain (paddedFineRewind_injection P n₀ η hp hu u₀ z a (0:Fin 1))
      (paddedRecord_injection P n₀ η hp hu u₀ (some z) (0:Fin 1))).symm
  have eq := switch_kept P n₀ u₀ η hp hu z a ρ
  change (∑ _ : Fin 1, embed (withRef ref N) (∑ _ : Fin 1, embed (withRef ref S) (nativeInput P n₀ u₀ ρ))) = _ at eq
  simp only [Fintype.sum_unique] at eq
  refine Eq.trans ?_ eq
  change embed (withRef ref M) (embed (withRef ref R) _) = _
  unfold nativeInput
  simp only [embed_embed,withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_assoc]
  rw [product]

end
end OwfCommit.V19CHVPublicFineRead

