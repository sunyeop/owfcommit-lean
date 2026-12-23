import V19CHVPublicFineRead

/-! Sum the entire public slot register after a Rewind. Occupied words
correspond to native fine paths, and the padding words carry no weight.
A test may identify any number of distinct fine paths. -/
namespace OwfCommit.V19CHVPublicOutcomeSum
open ClassicalInteraction Matrix V19HeavyParentInstrument V19CHVGlobalPadding V19CHVFullSpaceNode
open V19CHVHistoryRouter V19CHVPublicResponse V19CHVBranchTransport V19CHVRetainedTag V19CHVPublicFineRead
open scoped Classical Kronecker
noncomputable section
attribute [local instance] nodeFintype
set_option maxHeartbeats 1000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem sum_injection {A B C : Type} [Fintype A] [Fintype B] [AddCommMonoid C]
    (f : A ↪ B) (F : B → C) (off : ∀ b, b ∉ Set.range f → F b = 0) :
    ∑ b, F b = ∑ a, F (f a) := by
  let T := Finset.univ.image f
  have sub : T ⊆ Finset.univ := Finset.subset_univ _
  have eq : ∑ b ∈ T, F b = ∑ b, F b := Finset.sum_subset sub (by
    intro b _ missing
    apply off b
    rintro ⟨a,rfl⟩
    exact missing (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  rw [← eq]
  exact Finset.sum_image (fun a _ b _ hab => f.injective hab)

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q} (bank : Bank (Slot P r k p q)) (walk : Walk P r k p q)
  (encoded : Encoded P bank (Context.initial P) walk)
local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q
local notation "n₀" => (visited P walk)
local notation "L₀" => (nodeRows P (visited P walk))
local notation "site₀" => (location P r k p q (visited P walk))
local notation "depth₀" => (depth P (visited P walk))
local notation "u₀" => (fun t => bank t.1 : Rest (Slot P r k p q) (depth P (visited P walk)))
local notation "E₀" => (nativeInjection P r k p q (visited P walk) (fun t => bank t.1))
local notation "tag₀" => (slotEmbedding P r k p q (visited P walk))

open private OwfCommit.V19CHVRetainedTag.column from V19CHVRetainedTag

theorem unused_read (v : W depth₀) (unused : v ∉ Set.range tag₀) :
    tagRead P depth₀ v * E₀ = 0 := by
  ext x j : 1
  obtain ⟨⟨i,s⟩,rfl⟩ := (layout L₀).surjective j
  let actual := (focus W depth₀).symm ((i,tag₀ s),u₀)
  have col := occupied_entry P n₀ u₀ s x i
  rw [occupied,OwfCommit.V19CHVRetainedTag.column _ _ (fun a => basis L₀ a s)
    (by intro a b; simp [V19CHVRetainedTag.insert,basis,Equiv.symm_apply_eq])] at col
  have value : E₀ x (layout L₀ (i,s)) = if x = actual then 1 else 0 := col
  rw [tagRead,Matrix.diagonal_mul,value]
  by_cases atTag : x = actual
  · subst x
    have here : actual.2 depth₀ = tag₀ s :=
      congrArg (fun z : Active (d := d) W depth₀ × Rest W depth₀ => z.1.2)
        ((focus W depth₀).apply_symm_apply ((i,tag₀ s),u₀))
    have other : tag₀ s ≠ v := fun eq => unused ⟨s,eq⟩
    simp [here,other]
  · simp [atTag]

include encoded in
theorem unused_rewind (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((site₀).width+1))
    (h : Bits (site₀).width) (coin : Bool) (v : W depth₀) (unused : v ∉ Set.range tag₀) :
    refined P (transcript P walk) (site₀).pos depth₀ v η y h coin * E₀ = 0 := by
  have read := read_injection P bank walk encoded (xor (V19CHVIdealStrategy.want y h) coin)
  have fwd : publicGate P (transcript P walk) (InteractiveHashing.encodeRow (site₀).pos h) * E₀ = E₀ * gate L₀ h :=
    publicGate_native_injection P bank walk encoded h
  have norm := inverseRoot_injection P bank walk encoded η hp hu y
  unfold refined
  rw [Matrix.smul_mul]
  apply smul_eq_zero_of_right
  simp only [Matrix.mul_assoc,norm]
  rw [← Matrix.mul_assoc (publicGate P _ _),fwd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V19CHVPublicResponse.read P _ _),read]
  simp only [← Matrix.mul_assoc,unused_read P bank walk v unused,Matrix.zero_mul]

include encoded in
theorem rewind_report_sum (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits ((site₀).width+1))
    (h : Bits (site₀).width) (coin : Bool) {ref : ℕ} (ρ : JointOperator d ref)
    (score : W depth₀ → Matrix (G × Fin ref) (G × Fin ref) ℂ →ₗ[ℂ] ℂ) :
    (∑ v : W depth₀, score v (embed (withRef ref (refined P (transcript P walk) (site₀).pos depth₀ v η y h coin))
      (nativeInput P n₀ u₀ ρ))) = ∑ s : Workspace L₀, score (tag₀ s)
        (embed (withRef ref (occupied P n₀ u₀ s)) ((finishRow L₀ (rewind L₀ η hp hu y)).instrument.branch ⟨h,coin,s⟩ ρ)) := by
  let scoreAt (v : W depth₀) := score v (embed (withRef ref (refined P (transcript P walk) (site₀).pos depth₀ v η y h coin))
    (nativeInput P n₀ u₀ ρ))
  change (∑ v, scoreAt v) = _
  rw [sum_injection tag₀ scoreAt (by
    intro v off
    dsimp only [scoreAt]
    unfold nativeInput
    rw [embed_embed]
    simp only [withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul,unused_rewind P bank walk encoded η hp hu y h coin v off]
    simp [embed])]
  exact Finset.sum_congr rfl fun s _ => congrArg (score (tag₀ s))
    (public_rewind_kept P bank walk encoded η hp hu y ⟨h,coin,s⟩ ρ)

include encoded in
theorem switch_report_sum (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (z : Bits ((site₀).width+1))
    (h : Bits (site₀).width) (coin : Bool) {ref : ℕ} (ρ : JointOperator d ref)
    (score : W depth₀ → Matrix (G × Fin ref) (G × Fin ref) ℂ →ₗ[ℂ] ℂ) :
    let H := transcript P walk
    let σ := embed (withRef ref (recordKraus P H η hp hu (some z))) (nativeInput P n₀ u₀ ρ)
    (∑ v : W depth₀, score v (embed (withRef ref (refined P H (p+H.length) depth₀ v η z h coin)) σ)) =
      ∑ s : Workspace L₀, score (tag₀ s) (embed (withRef ref (occupied P n₀ u₀ s))
        ((finishRow L₀ (V19CHVFullSpaceNode.switch L₀ η hp hu)).instrument.branch ⟨some z,⟨h,coin,s⟩⟩ ρ)) := by
  let H := transcript P walk
  let R := recordKraus P (r := r) (k := k) (p := p) (q := q) H η hp hu (some z)
  let σ := embed (withRef ref R) (nativeInput P n₀ u₀ ρ)
  let M (v : W depth₀) := refined P H (p+H.length) depth₀ v η z h coin
  let scoreAt (v : W depth₀) := score v (embed (withRef ref (M v)) σ)
  change (∑ v, scoreAt v) = _
  have prev : R * E₀ = E₀ * (record L₀ η hp hu).instrument.kraus (some z) (0:Fin 1) :=
    record_restriction P bank walk encoded η hp hu (some z)
  have empty (v : W depth₀) (unused : v ∉ Set.range tag₀) : M v * E₀ = 0 := by
    dsimp only [M,H]
    rw [← (V19CHVPublicInstrument.routed_coordinates P walk).1]
    exact unused_rewind P bank walk encoded η hp hu z h coin v unused
  rw [sum_injection tag₀ scoreAt (by
    intro v off
    have total : (M v * R) * E₀ = 0 := by
      rw [Matrix.mul_assoc,prev,← Matrix.mul_assoc,empty v off,Matrix.zero_mul]
    dsimp only [scoreAt,σ]
    unfold nativeInput
    simp only [embed_embed,withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_assoc,total]
    simp [embed])]
  exact Finset.sum_congr rfl fun s _ => congrArg (score (tag₀ s))
    (public_switch_kept P bank walk encoded η hp hu z ⟨h,coin,s⟩ ρ)

end
end OwfCommit.V19CHVPublicOutcomeSum

