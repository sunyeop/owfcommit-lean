import OwfCommit.Extraction.CHV.BranchTransport

/-! A completed fine Rewind leaves a definite private tag in the current
slot. The sender can use this tag at later depths without measuring its
remaining private state or disturbing a reference system. -/
namespace OwfCommit.CHVRetainedTag
open ClassicalInteraction Matrix HeavyParentInstrument CHVFullSpaceNode
open scoped Classical Kronecker
noncomputable section

section Row
variable {d w : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)

def insert (s : Workspace P) : Matrix (Fin (dim P)) (Fin d) ℂ :=
  fun x i => if (layout P).symm x = (i,s) then 1 else 0

theorem factor_select {e : ℕ} (s : Workspace P) (A : Matrix (Fin (dim P)) (Fin e) ℂ) :
    insert P s * A.submatrix (fun i => basis P i s) id = select P s * A := by
  ext x j : 1
  obtain ⟨⟨i,t⟩,rfl⟩ := (layout P).surjective x
  by_cases same : t = s
  · subst t
    simp [insert, Matrix.mul_apply, select, Matrix.diagonal_apply, basis, ite_mul]
  · rw [select, Matrix.diagonal_mul]
    simp [insert, Matrix.mul_apply, same]

open private OwfCommit.CHVFullSpaceNode.discard_left from OwfCommit.Extraction.CHV.FullSpaceNode

theorem read_insert (s t : Workspace P) :
    (OutputChannel.discard d (workspaceDim P)).kraus (Fintype.equivFin (Workspace P) t) * insert P s =
      if t = s then (1 : Operator d) else 0 := by
  rw [OwfCommit.CHVFullSpaceNode.discard_left]
  ext i j : 1
  by_cases tag : t = s
  · subst t
    simp only [ite_true,Matrix.submatrix_apply,id_eq,insert,basis,Equiv.symm_apply_apply,Prod.mk.injEq,and_true]
    by_cases same : i = j
    · subst j
      simp
    · simp [same]
  · simp [tag,insert,basis]

open CHVBranchTransport in
theorem discard_insert (s : Workspace P) {r : ℕ} (ρ : JointOperator d r) :
    CHVRetainAncilla.discardRef (OutputChannel.discard d (workspaceDim P))
      (embed (withRef r (insert P s)) ρ) = ρ := by
  let term (i : Fin (workspaceDim P)) := embed (withRef r ((OutputChannel.discard d (workspaceDim P)).kraus i))
    (embed (withRef r (insert P s)) ρ)
  change ∑ i : Fin (workspaceDim P), term i = _
  rw [← (Fintype.equivFin (Workspace P)).sum_comp term]
  dsimp only [term]
  simp only [embed_embed,withRef,← Matrix.mul_kronecker_mul, Matrix.one_mul,read_insert]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp [embed]
  · intro t _ other
    simp [other,embed]

open private OwfCommit.CHVIdealStrategy.stepKraus from OwfCommit.Extraction.CHV.IdealStrategy
theorem rewind_supported (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (y : Bits (w+1))
    (a : (rewind P η hp hu y).Path) (i : Fin ((rewind P η hp hu y).instrument.rank a)) :
    select P a.2.2 * (rewind P η hp hu y).instrument.kraus a i =
      (rewind P η hp hu y).instrument.kraus a i := by
  have idem : select P a.2.2 * select P a.2.2 = select P a.2.2 := by
    unfold OwfCommit.CHVFullSpaceNode.select
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  change _ * (OwfCommit.CHVIdealStrategy.stepKraus (rows P) η y a i * rewindNormalization P η y) =
    OwfCommit.CHVIdealStrategy.stepKraus (rows P) η y a i * rewindNormalization P η y
  unfold OwfCommit.CHVIdealStrategy.stepKraus
  split
  · simp only [← Matrix.mul_assoc,Matrix.mul_smul]
    change _ • ((select P a.2.2 * (select P a.2.2 * gate P a.1))) * _ = _
    rw [← Matrix.mul_assoc,idem]
    rfl
  · simp
end Row

section Global
open CHVGlobalPadding CHVBranchTransport
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {m k p : ℕ} {q : Q} (n : Node P m k p q) (u : Rest (Slot P m k p q) (depth P n))
local notation "L₀" => (nodeRows P n)
local notation "E₀" => (nativeInjection P m k p q n u)

def occupied (s : Workspace L₀) := E₀ * insert L₀ s

private theorem column {A B C : Type} [Fintype B] [DecidableEq B] (K : Matrix A B ℂ) (M : Matrix B C ℂ)
    (f : C → B) (entries : ∀ b c, M b c = if b = f c then 1 else 0) (x : A) (j : C) :
    (K * M) x j = K x (f j) := by
  simp [Matrix.mul_apply,entries,mul_ite]

open private OwfCommit.CHVGlobalPadding.inputBlock from OwfCommit.Extraction.CHV.GlobalPadding
open private OwfCommit.CHVQueryExecution.includeBasis from OwfCommit.Extraction.CHV.QueryExecution

/-- Entries of the post-operation injection explicitly set the one active
slot and preserve every preceding or future spectator slot. -/
theorem occupied_entry (s : Workspace L₀) (x : Global P m k p q) (j : Fin d) :
    occupied P n u s x j = if x = (focus (Slot P m k p q) (depth P n)).symm
      ((j,slotEmbedding P m k p q n s),u) then 1 else 0 := by
  have eq : ∀ b c, insert L₀ s b c = if b = basis L₀ c s then (1:ℂ) else 0 := by
    intro b c
    simp [insert,basis,Equiv.symm_apply_eq]
  rw [occupied,column _ _ (fun c => basis L₀ c s) eq,nativeInjection]
  rw [column (inject (Slot P m k p q) (depth P n) u) (OwfCommit.CHVGlobalPadding.inputBlock P m k p q n)
    (activeEmbedding P m k p q n) (fun _ _ => rfl) x (basis L₀ j s)]
  simp [inject,activeEmbedding,basis]

def bankInjection (bank : Bank (Slot P m k p q)) : Matrix (Global P m k p q) (Fin d) ℂ :=
  fun x i => if x = (i,bank) then 1 else 0

theorem occupied_bank (bank : Bank (Slot P m k p q)) (s : Workspace L₀)
    (current : bank (depth P n) = slotEmbedding P m k p q n s) :
    occupied P n (fun t => bank t.1) s = bankInjection P bank := by
  ext x j : 1
  have eq : focus (Slot P m k p q) (depth P n) (j,bank) =
      ((j,slotEmbedding P m k p q n s),(fun t => bank t.1 : Rest (Slot P m k p q) (depth P n))) := by
    change ((j,bank (depth P n)),(fun t => bank t.1 : Rest (Slot P m k p q) (depth P n))) = _
    rw [current]
  rw [occupied_entry,← eq,Equiv.symm_apply_apply]
  rfl

/-- The same physical bank is a valid incoming state for a subsequent
node whose slot is blank. Previous tags are retained in its spectators. -/
theorem next_input (bank : Bank (Slot P m k p q)) (s : Workspace L₀)
    (current : bank (depth P n) = slotEmbedding P m k p q n s) (next : Node P m k p q)
    (blank : bank (depth P next) = 0) :
    occupied P n (fun t => bank t.1) s = nativeInjection P m k p q next (fun t => bank t.1) *
      initRegister (nodeRows P next) := by
  change _ = occupied P next (fun t => bank t.1) none
  rw [occupied_bank P n bank s current, occupied_bank P next bank none (by simpa using blank)]

theorem marginal_occupied (s : Workspace L₀) {r : ℕ} (ρ : JointOperator d r) :
    nativeMarginal P n (embed (withRef r (occupied P n u s)) ρ) = ρ := by
  have product : withRef r (occupied P n u s) = withRef r E₀ * withRef r (insert L₀ s) := by
    simp only [occupied,withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [product,← embed_embed,nativeMarginal_embed]
  exact discard_insert L₀ s ρ

theorem padded_fine_tag (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (y : Bits ((location P m k p q n).width+1)) (a : (rewind L₀ η hp hu y).Path)
    (i : Fin ((rewind L₀ η hp hu y).instrument.rank a)) :
    paddedFineRewind P n η y a * E₀ = occupied P n u a.2.2 *
      ((rewind L₀ η hp hu y).instrument.kraus a i).submatrix (fun j => basis L₀ j a.2.2) id := by
  rw [paddedFineRewind_injection P n η hp hu u y a i, occupied, Matrix.mul_assoc,
    factor_select, rewind_supported]

private theorem embedded_fine (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (y : Bits ((location P m k p q n).width+1)) (a : (rewind L₀ η hp hu y).Path)
    {r : ℕ} (σ : JointOperator (dim L₀) r) :
    ∃ τ : JointOperator d r, applyKraus (fun (_ : Fin ((rewind L₀ η hp hu y).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η y a)) (embed (withRef r E₀) σ) =
        embed (withRef r (occupied P n u a.2.2)) τ := by
  let K := ((rewind L₀ η hp hu y).instrument.kraus a (0 : Fin 1)).submatrix (fun j => basis L₀ j a.2.2) id
  refine ⟨embed (withRef r K) σ, ?_⟩
  change (∑ _ : Fin 1, embed (withRef r (paddedFineRewind P n η y a)) (embed (withRef r E₀) σ)) = _
  rw [Fintype.sum_unique,embed_embed,embed_embed]
  simp only [K,withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [padded_fine_tag P n u η hp hu y a (0 : Fin 1)]

/-- Before tracing any workspace, the physical branch consists of its
recorded tag together with the exact private state of the native branch. -/
theorem rewind_kept (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (y : Bits ((location P m k p q n).width+1)) (a : (rewind L₀ η hp hu y).Path)
    {r : ℕ} (ρ : JointOperator d r) :
    let global := applyKraus (fun (_ : Fin ((rewind L₀ η hp hu y).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η y a)) (nativeInput P n u ρ)
    global = embed (withRef r (occupied P n u a.2.2))
      ((finishRow L₀ (rewind L₀ η hp hu y)).instrument.branch a ρ) := by
  let σ := CHVRetainAncilla.embedInput (initRegister L₀) ρ
  let out := applyKraus (fun (_ : Fin ((rewind L₀ η hp hu y).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η y a)) (nativeInput P n u ρ)
  obtain ⟨τ,tag⟩ := embedded_fine P n u η hp hu y a σ
  change out = _ at tag
  have state := padded_rewind_branch P n η hp hu u y a ρ
  change nativeMarginal P n out = _ at state
  rw [tag,marginal_occupied] at state
  exact tag.trans (congrArg (embed (withRef r (occupied P n u a.2.2))) state)

theorem switch_kept (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (z : Bits ((location P m k p q n).width+1)) (a : (rewind L₀ η hp hu z).Path)
    {r : ℕ} (ρ : JointOperator d r) :
    let before := applyKraus (fun i => withRef r (paddedRecord P n η hp hu (some z) i)) (nativeInput P n u ρ)
    let out := applyKraus (fun (_ : Fin ((rewind L₀ η hp hu z).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η z a)) before
    out = embed (withRef r (occupied P n u a.2.2))
      ((finishRow L₀ (CHVFullSpaceNode.switch L₀ η hp hu)).instrument.branch ⟨some z,a⟩ ρ) := by
  let σ := CHVRetainAncilla.embedInput (initRegister L₀) ρ
  let K := (record L₀ η hp hu).instrument.kraus (some z)
  let before := applyKraus (fun i => withRef r (paddedRecord P n η hp hu (some z) i)) (nativeInput P n u ρ)
  have first : before = embed (withRef r E₀) (applyKraus (fun i => withRef r (K i)) σ) :=
    apply_embed _ _ _ (fun i => ref_intertwine E₀ _ _ (paddedRecord_injection P n η hp hu u (some z) i) r) σ
  obtain ⟨τ,tag⟩ := embedded_fine P n u η hp hu z a (applyKraus (fun i => withRef r (K i)) σ)
  rw [← first] at tag
  have state := padded_switch_branch P n η hp hu u z a ρ
  change nativeMarginal P n (applyKraus _ before) = _ at state
  rw [tag,marginal_occupied] at state
  exact tag.trans (congrArg (embed (withRef r (occupied P n u a.2.2))) state)

/-- After the fine read the very same global state can feed the next
node. The intermediate state still contains the private transcript and
the equation permits entanglement with an untouched reference. -/
theorem padded_next_state (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)
    (y : Bits ((location P m k p q n).width+1)) (a : (rewind L₀ η hp hu y).Path)
    (i : Fin ((rewind L₀ η hp hu y).instrument.rank a)) (bank : Bank (Slot P m k p q))
    (current : bank (depth P n) = slotEmbedding P m k p q n a.2.2) (next : Node P m k p q)
    (blank : bank (depth P next) = 0) {r : ℕ} (ρ : JointOperator (dim L₀) r) :
    let prev := nativeInjection P m k p q n (fun t => bank t.1)
    let fresh := nativeInjection P m k p q next (fun t => bank t.1) * initRegister (nodeRows P next)
    let K := ((rewind L₀ η hp hu y).instrument.kraus a i).submatrix (fun j => basis L₀ j a.2.2) id
    embed (withRef r (paddedFineRewind P n η y a)) (embed (withRef r prev) ρ) =
      embed (withRef r fresh) (embed (withRef r K) ρ) := by
  dsimp only
  rw [embed_embed, embed_embed]
  simp only [withRef, ← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [padded_fine_tag P n _ η hp hu y a i, next_input P n bank a.2.2 current next blank]

end Global
end
end OwfCommit.CHVRetainedTag
