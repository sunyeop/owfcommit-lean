import V19CHVBitRefinement

/-! Transport one complete CHV node through its rectangular sender-space
injection. The two operations use the same initialized workspace, and
the marginal is taken after both operations. -/
namespace OwfCommit.V19CHVBranchTransport

open ClassicalInteraction Matrix V19HeavyParentInstrument
open scoped Classical Kronecker ComplexOrder MatrixOrder
noncomputable section

section Transport

variable {A G I J : Type} [Fintype A] [Fintype G] [Fintype I] [Fintype J]

def embed (E : Matrix G A ℂ) (ρ : Matrix A A ℂ) : Matrix G G ℂ := E * ρ * Eᴴ

def applyKraus (K : I → Matrix A A ℂ) (ρ : Matrix A A ℂ) : Matrix A A ℂ :=
  ∑ i, embed (K i) ρ

omit [Fintype G] in
theorem embed_embed {B : Type} [Fintype B] (E : Matrix G A ℂ) (K : Matrix A B ℂ) (ρ : Matrix B B ℂ) :
    embed E (embed K ρ) = embed (E * K) ρ := by
  simp only [embed,Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype G] in
theorem embed_sum (E : Matrix G A ℂ) (σ : I → Matrix A A ℂ) :
    embed E (∑ i, σ i) = ∑ i, embed E (σ i) := by
  simp only [embed,Matrix.mul_sum,Matrix.sum_mul]

theorem apply_embed (E : Matrix G A ℂ) (M : I → Matrix G G ℂ) (K : I → Matrix A A ℂ)
    (intertwines : ∀ i, M i * E = E * K i) (ρ : Matrix A A ℂ) :
    applyKraus M (embed E ρ) = embed E (applyKraus K ρ) := by
  simp only [applyKraus,embed_sum,embed_embed,intertwines]

/-- Match the entire unnormalized branch of two successive operations.
The intermediate state is still embedded in the same workspace. -/
theorem pair_embed (E : Matrix G A ℂ)
    (M : I → Matrix G G ℂ) (N : J → Matrix G G ℂ)
    (K : I → Matrix A A ℂ) (L : J → Matrix A A ℂ)
    (first : ∀ i, M i * E = E * K i) (second : ∀ j, N j * E = E * L j)
    (ρ : Matrix A A ℂ) :
    applyKraus N (applyKraus M (embed E ρ)) = embed E (applyKraus L (applyKraus K ρ)) := by
  rw [apply_embed E M K first,apply_embed E N L second]

def withRef {B : Type} (r : ℕ) (E : Matrix B A ℂ) : Matrix (B × Fin r) (A × Fin r) ℂ :=
  E ⊗ₖ (1 : Operator r)

theorem ref_intertwine (E : Matrix G A ℂ) (M : Matrix G G ℂ) (K : Matrix A A ℂ)
    (eq : M * E = E * K) (r : ℕ) : withRef r M * withRef r E = withRef r E * withRef r K := by
  simp only [withRef,← Matrix.mul_kronecker_mul,Matrix.one_mul,eq]

theorem pair_embed_ref (E : Matrix G A ℂ)
    (M : I → Matrix G G ℂ) (N : J → Matrix G G ℂ)
    (K : I → Matrix A A ℂ) (L : J → Matrix A A ℂ)
    (first : ∀ i, M i * E = E * K i) (second : ∀ j, N j * E = E * L j)
    {r : ℕ} (ρ : Matrix (A × Fin r) (A × Fin r) ℂ) :
    applyKraus (fun j => withRef r (N j)) (applyKraus (fun i => withRef r (M i)) (embed (withRef r E) ρ)) =
      embed (withRef r E) (applyKraus (fun j => withRef r (L j)) (applyKraus (fun i => withRef r (K i)) ρ)) :=
  pair_embed _ _ _ _ _ (fun i => ref_intertwine E _ _ (first i) r) (fun j => ref_intertwine E _ _ (second j) r) ρ

omit [Fintype A] in
theorem ref_isometry [DecidableEq A] (E : Matrix G A ℂ) (iso : Eᴴ * E = 1) (r : ℕ) :
    (withRef r E)ᴴ * withRef r E = 1 := by
  rw [withRef,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    iso,Matrix.one_mul,Matrix.one_kronecker_one]

theorem recover_embed [DecidableEq A] (E : Matrix G A ℂ) (iso : Eᴴ * E = 1) (ρ : Matrix A A ℂ) :
    embed Eᴴ (embed E ρ) = ρ := by
  rw [embed_embed,iso]
  simp [embed]

omit [Fintype G] in
private theorem submatrix_embed {B : Type} (f : B → G) (E : Matrix G A ℂ) (ρ : Matrix A A ℂ) :
    (embed E ρ).submatrix f f = embed (E.submatrix f id) ρ := by
  ext i j : 1
  simp only [embed,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,id_eq]

end Transport

section History

open V19CHVHistoryTrace

variable {A G H I J : Type} [Fintype A] [Fintype G] [Fintype H] [DecidableEq H] [Fintype I] [Fintype J]

omit [Fintype G] in
private theorem sector_embed (E : H → Matrix G A ℂ) (ρ : Matrix (A × H) (A × H) ℂ) (h : H) :
    sector (embed (blockDiagonal E) ρ) h = embed (E h) (sector ρ h) := by
  ext i j : 1
  simp [sector,embed,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
    Matrix.conjTranspose_apply,ite_mul,apply_ite]

/-- Trace the old history after the chosen pair branch. The input may
contain off-diagonal history blocks and either active space can include
an untouched reference. -/
theorem history_pair_marginal (E : H → Matrix G A ℂ)
    (M : I → H → Matrix G G ℂ) (N : J → H → Matrix G G ℂ)
    (K : I → H → Matrix A A ℂ) (L : J → H → Matrix A A ℂ)
    (first : ∀ i h, M i h * E h = E h * K i h) (second : ∀ j h, N j h * E h = E h * L j h)
    (ρ : Matrix (A × H) (A × H) ℂ) :
    traceHistory (applyControlled N (applyControlled M (embed (blockDiagonal E) ρ))) =
      ∑ h, embed (E h) (applySector L h (applySector K h (sector ρ h))) := by
  have firstBlock (i : I) : blockDiagonal (M i) * blockDiagonal E = blockDiagonal E * blockDiagonal (K i) := by
    rw [← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
    exact congrArg blockDiagonal (funext (first i))
  have secondBlock (j : J) : blockDiagonal (N j) * blockDiagonal E = blockDiagonal E * blockDiagonal (L j) := by
    rw [← Matrix.blockDiagonal_mul,← Matrix.blockDiagonal_mul]
    exact congrArg blockDiagonal (funext (second j))
  have branch := pair_embed (blockDiagonal E) (fun i => blockDiagonal (M i)) (fun j => blockDiagonal (N j))
    (fun i => blockDiagonal (K i)) (fun j => blockDiagonal (L j)) firstBlock secondBlock ρ
  change traceHistory (applyKraus (fun j => blockDiagonal (N j))
    (applyKraus (fun i => blockDiagonal (M i)) (embed (blockDiagonal E) ρ))) = _
  rw [branch,traceHistory]
  change (∑ h, sector (embed (blockDiagonal E) (applyControlled L (applyControlled K ρ))) h) = _
  simp only [sector_embed,sector_controlled]

end History

section Spectator

open V19CHVGlobalPadding

variable {A : Type} [Fintype A] [DecidableEq A] {d r : ℕ} (W : A → Type) [∀ a, Fintype (W a)]
variable {V : Type} [Fintype V] (a : A)

private def spectatorSlice (h : Rest W a) (i : Active (d := d) W a × Fin r) : Space (d := d) W × Fin r :=
  ((focus W a).symm (i.1,h),i.2)

def spectatorMarginal (σ : Matrix (Space (d := d) W × Fin r) (Space (d := d) W × Fin r) ℂ) :
    Matrix (Active (d := d) W a × Fin r) (Active (d := d) W a × Fin r) ℂ :=
  ∑ h : Rest W a, σ.submatrix (spectatorSlice W a h) (spectatorSlice W a h)

omit [Fintype V] in
private theorem injection_entry (u : Rest W a) (E : Matrix (Active (d := d) W a) V ℂ)
    (i : Active (d := d) W a) (h : Rest W a) (j : V) :
    (inject (d := d) W a u * E : Matrix (Space (d := d) W) V ℂ) ((focus W a).symm (i,h)) j =
      if h = u then E i j else 0 := by
  rw [Matrix.mul_apply]
  simp only [inject,(focus W a).symm.injective.eq_iff,Prod.mk.injEq,ite_mul,one_mul,zero_mul]
  by_cases same : h = u
  · subst h
    simp
  · simp [same]

theorem spectatorMarginal_embed (u : Rest W a) (E : Matrix (Active (d := d) W a) V ℂ)
    (ρ : Matrix (V × Fin r) (V × Fin r) ℂ) :
    spectatorMarginal W a (embed (withRef r (inject W a u * E)) ρ) = embed (withRef r E) ρ := by
  let L := withRef r (inject W a u * E)
  have restrict (h : Rest W a) : L.submatrix (spectatorSlice W a h) id =
      if h = u then withRef r E else 0 := by
    ext ⟨i,t⟩ ⟨j,v⟩ : 1
    by_cases same : h = u <;> simp [L,withRef,spectatorSlice,injection_entry,same]
  change spectatorMarginal W a (embed L ρ) = _
  unfold spectatorMarginal
  simp_rw [submatrix_embed,restrict]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp
  · intro h _ different
    simp [different,embed]

def recoverSpectator [DecidableEq V] (E : Matrix (Active (d := d) W a) V ℂ)
    (σ : Matrix (Space (d := d) W × Fin r) (Space (d := d) W × Fin r) ℂ) :
    Matrix (V × Fin r) (V × Fin r) ℂ :=
  embed (withRef r E)ᴴ (spectatorMarginal W a σ)

theorem recoverSpectator_embed [DecidableEq V] (u : Rest W a) (E : Matrix (Active (d := d) W a) V ℂ)
    (iso : Eᴴ * E = 1) (ρ : Matrix (V × Fin r) (V × Fin r) ℂ) :
    recoverSpectator W a E (embed (withRef r (inject W a u * E)) ρ) = ρ := by
  rw [recoverSpectator,spectatorMarginal_embed]
  exact recover_embed _ (ref_isometry E iso r) ρ

end Spectator

section Native

open V19CHVGlobalPadding
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19CHVGlobalPadding.inputBlock from V19CHVGlobalPadding
open private OwfCommit.V19CHVQueryExecution.include_isometry from V19CHVQueryExecution
open private OwfCommit.V19CHVIdealStrategy.nextAfterRecord from V19CHVIdealStrategy

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {m k p : ℕ} {q : Q} (n : Node P m k p q) (u : Rest (Slot P m k p q) (depth P n))

local notation "rows₀" => (nodeRows P n)
local notation "k₀" => (location P m k p q n).width
local notation "G₀" => (Global P m k p q)
local notation "ι₀" => (nativeInjection P m k p q n u)
local notation "D₀" => (OutputChannel.discard d (V19CHVFullSpaceNode.workspaceDim rows₀))

def nativeInput {r : ℕ} (ρ : JointOperator d r) : Matrix (G₀ × Fin r) (G₀ × Fin r) ℂ :=
  embed (withRef r ι₀) (V19CHVRetainAncilla.embedInput (V19CHVFullSpaceNode.initRegister rows₀) ρ)

/-- Sum all spectators, undo the active padding, and trace the row
workspace. The reference index stays in the output. -/
def nativeMarginal {r : ℕ} (σ : Matrix (G₀ × Fin r) (G₀ × Fin r) ℂ) : JointOperator d r :=
  V19CHVRetainAncilla.discardRef D₀
    (recoverSpectator (Slot P m k p q) (depth P n) (OwfCommit.V19CHVGlobalPadding.inputBlock P m k p q n) σ)

theorem nativeMarginal_embed {r : ℕ} (ρ : JointOperator (V19CHVFullSpaceNode.dim rows₀) r) :
    nativeMarginal P n (embed (withRef r ι₀) ρ) = V19CHVRetainAncilla.discardRef D₀ ρ := by
  have iso : let E := OwfCommit.V19CHVGlobalPadding.inputBlock P m k p q n; Eᴴ * E = 1 :=
    OwfCommit.V19CHVQueryExecution.include_isometry (activeEmbedding P m k p q n)
  exact congrArg (V19CHVRetainAncilla.discardRef D₀)
    (recoverSpectator_embed (Slot P m k p q) (depth P n) u
      (OwfCommit.V19CHVGlobalPadding.inputBlock P m k p q n) iso ρ)

variable (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)

local notation "record₀" => (V19CHVFullSpaceNode.record rows₀ η ηpos ηupper)
local notation "rewind₀" => (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper)
local notation "switch₀" => (V19CHVFullSpaceNode.switch rows₀ η ηpos ηupper)

/-- A selected successful Record outcome and any complete Rewind path
agree with the native switch, including paths decoded as abort. Both
Kraus intertwining laws concern the same occupied spectator sector. -/
theorem native_switch_branch (z : Bits (k₀+1)) (a : (rewind₀ z).Path)
    (M : Fin 1 → Matrix G₀ G₀ ℂ) (N : Fin ((rewind₀ z).instrument.rank a) → Matrix G₀ G₀ ℂ)
    (first : ∀ i, M i * ι₀ = ι₀ * (record₀).instrument.kraus (some z) i)
    (second : ∀ i, N i * ι₀ = ι₀ * (rewind₀ z).instrument.kraus a i)
    {r : ℕ} (ρ : JointOperator d r) :
    nativeMarginal P n (applyKraus (fun i => withRef r (N i))
      (applyKraus (fun i => withRef r (M i)) (nativeInput P n u ρ))) =
      (V19CHVFullSpaceNode.finishRow rows₀ switch₀).instrument.branch ⟨some z,a⟩ ρ := by
  let σ := V19CHVRetainAncilla.embedInput (V19CHVFullSpaceNode.initRegister rows₀) ρ
  have eq := pair_embed_ref ι₀ M N ((record₀).instrument.kraus (some z)) ((rewind₀ z).instrument.kraus a)
    first second σ
  change nativeMarginal P n (applyKraus (fun i => withRef r (N i))
    (applyKraus (fun i => withRef r (M i)) (embed (withRef r ι₀) σ))) = _
  rw [eq,nativeMarginal_embed P n u]
  exact (V19CHVFullSpaceNode.finishSwitch_branch rows₀ η ηpos ηupper z a ρ).symm

private theorem switch_none_branch {r : ℕ} (ρ : JointOperator (V19CHVFullSpaceNode.dim rows₀) r) :
    (switch₀).instrument.branch ⟨none,()⟩ ρ = (record₀).instrument.branch none ρ := by
  let F := record₀
  let J (o : F.Path) := OwfCommit.V19CHVIdealStrategy.nextAfterRecord (V19CHVFullSpaceNode.rows rows₀)
    η ηpos ηupper o
  refine (@keepDependent_branch _ F.Path F.pathFintype (fun t => (J t).Path) (fun t => (J t).pathFintype)
    F.instrument (fun t => (J t).instrument) r ρ none ()).trans ?_
  change (InstrumentComposition.sample (PMF.pure ()) _).branch () (F.instrument.branch none ρ) = _
  rw [InstrumentComposition.sample_branch]
  simp [F]

/-- The residual Record outcome aborts without any Rewind. Its weight
and post-state are transported with the same workspace convention. -/
theorem native_record_abort (M : Fin 1 → Matrix G₀ G₀ ℂ)
    (first : ∀ i, M i * ι₀ = ι₀ * (record₀).instrument.kraus none i)
    {r : ℕ} (ρ : JointOperator d r) :
    nativeMarginal P n (applyKraus (fun i => withRef r (M i)) (nativeInput P n u ρ)) =
      (V19CHVFullSpaceNode.finishRow rows₀ switch₀).instrument.branch ⟨none,()⟩ ρ := by
  let σ := V19CHVRetainAncilla.embedInput (V19CHVFullSpaceNode.initRegister rows₀) ρ
  have eq := apply_embed (withRef r ι₀) (fun i => withRef r (M i))
    (fun i => withRef r ((record₀).instrument.kraus none i)) (fun i => ref_intertwine _ _ _ (first i) r) σ
  change nativeMarginal P n (applyKraus (fun i => withRef r (M i)) (embed (withRef r ι₀) σ)) = _
  rw [eq,nativeMarginal_embed P n u]
  exact (congrArg (V19CHVRetainAncilla.discardRef D₀)
    (switch_none_branch P n η ηpos ηupper σ).symm).trans
      (V19CHVFullSpaceNode.finishRow_branch rows₀ switch₀ ⟨none,()⟩ ρ).symm

end Native

section Padded

open V19CHVGlobalPadding
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open private OwfCommit.V19CHVPaddedRead.coords from V19CHVPaddedRead
open private OwfCommit.V19CHVIdealStrategy.stepKraus OwfCommit.V19CHVIdealStrategy.weight
  OwfCommit.V19CHVIdealStrategy.count from V19CHVIdealStrategy

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {m k p : ℕ} {q : Q} (n : Node P m k p q)
  (η : ℝ) (ηpos : 0 < η) (ηupper : η ≤ 1/2)

local notation "rows₀" => (nodeRows P n)
local notation "k₀" => (location P m k p q n).width
local notation "G₀" => (Global P m k p q)
local notation "Local₀" => (V19CHVFullSpaceNode.dim rows₀)
local notation "axes" => (OwfCommit.V19CHVPaddedRead.coords P (r := m) (k := k) (p := p) (q := q))

private def fromFinite (M : Operator (Fintype.card G₀)) : Matrix G₀ G₀ ℂ :=
  M.submatrix (axes).symm (axes).symm

local notation "unflat" => (fromFinite P (m := m) (k := k) (p := p) (q := q))

/-- Convert an intertwiner from the finite indices of the padded binary
instrument to the actual global bank coordinates. -/
private theorem fromFinite_intertwine (u : Rest (Slot P m k p q) (depth P n))
    (M : Operator (Fintype.card G₀)) (K : Operator Local₀)
    (law : M * V19CHVPaddedRead.insertion P n u = V19CHVPaddedRead.insertion P n u * K) :
    unflat M * nativeInjection P m k p q n u = nativeInjection P m k p q n u * K := by
  let E := nativeInjection P m k p q n u
  have reindex : (E.submatrix axes id).submatrix (axes).symm id = E := by
    ext x y : 1
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
  have L := Matrix.submatrix_mul_equiv M (E.submatrix axes id) (axes).symm (axes).symm id
  have R := Matrix.submatrix_mul_equiv (E.submatrix axes id) K (axes).symm (Equiv.refl _) id
  simp only [reindex,Equiv.coe_refl,Matrix.submatrix_id_id] at L R
  exact L.trans ((congrArg (fun A => A.submatrix (axes).symm id) law).trans R.symm)

def paddedRecord (z : Option (Bits (k₀+1))) (i : Fin 1) : Matrix G₀ G₀ ℂ :=
  unflat ((V19CHVIdealStrategy.record (V19CHVPaddedRead.rows P n) η ηpos ηupper).instrument.kraus z i)

theorem paddedRecord_injection (u : Rest (Slot P m k p q) (depth P n))
    (z : Option (Bits (k₀+1))) (i : Fin 1) :
    paddedRecord P n η ηpos ηupper z i * nativeInjection P m k p q n u =
      nativeInjection P m k p q n u * (V19CHVFullSpaceNode.record rows₀ η ηpos ηupper).instrument.kraus z i :=
  fromFinite_intertwine P n u _ _ (V19CHVPaddedRead.record_injection P n u η ηpos ηupper z i)

private def paddedInverse (y : Bits (k₀+1)) : Matrix G₀ G₀ ℂ :=
  unflat (CFC.sqrt (V19CHVPaddedRead.gram P n η y))⁻¹

private abbrev Fine := Σ _h : Bits k₀, Bool × V19CHVFullSpaceNode.Workspace rows₀

/-- Resolve a fine workspace tag after the compatibility-filtered
forward call. The inverse root always uses the exhaustive binary Gram. -/
def paddedFineRewind (y : Bits (k₀+1)) (a : Fine P n) : Matrix G₀ G₀ ℂ :=
  Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η a.2.1 / OwfCommit.V19CHVIdealStrategy.count k₀) •
    (V19CHVBlockwise.paddedRead P n (V19CHVFullSpaceNode.select rows₀ a.2.2) *
      V19CHVPaddedRead.binaryRead P n (xor (V19CHVIdealStrategy.want y a.1) a.2.1) *
      nativeGate P m k p q n a.1 * paddedInverse P n η y)

theorem paddedFineRewind_injection (u : Rest (Slot P m k p q) (depth P n)) (y : Bits (k₀+1))
    (a : (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).Path)
    (i : Fin ((V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).instrument.rank a)) :
    paddedFineRewind P n η y a * nativeInjection P m k p q n u =
      nativeInjection P m k p q n u * (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).instrument.kraus a i := by
  let E := nativeInjection P m k p q n u
  let h := a.1
  let s := a.2.2
  let b := xor (V19CHVIdealStrategy.want y h) a.2.1
  let L := V19CHVFullSpaceNode.select rows₀ s * V19CHVFullSpaceNode.gate rows₀ h
  let rate := Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η a.2.1 / OwfCommit.V19CHVIdealStrategy.count k₀)
  have norm : paddedInverse P n η y * E = E * V19CHVFullSpaceNode.rewindNormalization rows₀ η y :=
    fromFinite_intertwine P n u _ _ (V19CHVPaddedRead.inverseSqrt_gram_injection P n u η ηpos ηupper y)
  have bit : V19CHVIdealStrategy.bit (V19CHVFullSpaceNode.rows rows₀) h s = V19CHVFullSpaceNode.binary rows₀ s := rfl
  change paddedFineRewind P n η y a * E = E *
    (OwfCommit.V19CHVIdealStrategy.stepKraus (V19CHVFullSpaceNode.rows rows₀) η y a i *
      V19CHVFullSpaceNode.rewindNormalization rows₀ η y)
  have refined := V19CHVBitRefinement.after_operator P n u h s b _ _ norm
  unfold paddedFineRewind
  calc
    _ = E * (rate • ((if V19CHVFullSpaceNode.binary rows₀ s = b then L else 0) *
        V19CHVFullSpaceNode.rewindNormalization rows₀ η y)) := by
      rw [Matrix.smul_mul,refined,Matrix.mul_smul]
    _ = _ := by
      unfold OwfCommit.V19CHVIdealStrategy.stepKraus
      change _ = E * ((if V19CHVIdealStrategy.bit (V19CHVFullSpaceNode.rows rows₀) h s = b then rate • L else 0) *
        V19CHVFullSpaceNode.rewindNormalization rows₀ η y)
      rw [bit]
      split
      · rw [Matrix.smul_mul]
      · simp

include ηpos ηupper in
/-- A fine read can assign every unused padded coordinate to an extra
abort outcome. That outcome has zero amplitude on the occupied input
sector, even after the full spectral normalization and binary response. -/
theorem padded_rewind_unused_zero (u : Rest (Slot P m k p q) (depth P n)) (y : Bits (k₀+1))
    (h : Bits k₀) (b : Bool) :
    ((1 - V19CHVBlockwise.paddedRead P n (1 : Operator Local₀)) * V19CHVPaddedRead.binaryRead P n b *
      nativeGate P m k p q n h * paddedInverse P n η y) * nativeInjection P m k p q n u = 0 := by
  let E := nativeInjection P m k p q n u
  let unused := 1 - V19CHVBlockwise.paddedRead P n (1 : Operator Local₀)
  have noUnused : unused * E = 0 := by
    change (1 - V19CHVBlockwise.paddedRead P n (1 : Operator Local₀)) * E = 0
    rw [Matrix.sub_mul,Matrix.one_mul,V19CHVBlockwise.paddedRead_injection P n u,Matrix.mul_one,sub_self]
  have norm : paddedInverse P n η y * E = E * V19CHVFullSpaceNode.rewindNormalization rows₀ η y :=
    fromFinite_intertwine P n u _ _ (V19CHVPaddedRead.inverseSqrt_gram_injection P n u η ηpos ηupper y)
  change (unused * V19CHVPaddedRead.binaryRead P n b * nativeGate P m k p q n h * paddedInverse P n η y) * E = 0
  simp only [Matrix.mul_assoc,norm]
  rw [← Matrix.mul_assoc (nativeGate P m k p q n h),nativeGate_injection,
    ← Matrix.mul_assoc (V19CHVPaddedRead.binaryRead P n b),
    ← Matrix.mul_assoc (V19CHVPaddedRead.binaryRead P n b),V19CHVPaddedRead.binaryRead_injection]
  simp only [← Matrix.mul_assoc]
  change (unused * E) * _ * _ * _ = 0
  simp only [noUnused,Matrix.zero_mul]

theorem padded_rewind_branch (u : Rest (Slot P m k p q) (depth P n)) (y : Bits (k₀+1))
    (a : (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).Path) {r : ℕ} (ρ : JointOperator d r) :
    nativeMarginal P n (applyKraus (fun (_ : Fin ((V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η y a)) (nativeInput P n u ρ)) =
      (V19CHVFullSpaceNode.finishRow rows₀ (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y)).instrument.branch a ρ := by
  let σ := V19CHVRetainAncilla.embedInput (V19CHVFullSpaceNode.initRegister rows₀) ρ
  let K := (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).instrument.kraus a
  have eq := apply_embed (withRef r (nativeInjection P m k p q n u))
    (fun (_ : Fin ((V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η y a)) (fun i => withRef r (K i))
    (fun i => ref_intertwine _ _ _ (paddedFineRewind_injection P n η ηpos ηupper u y a i) r) σ
  change nativeMarginal P n (applyKraus (fun (_ : Fin ((V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper y).instrument.rank a)) =>
    withRef r (paddedFineRewind P n η y a)) (embed (withRef r (nativeInjection P m k p q n u)) σ)) = _
  rw [eq,nativeMarginal_embed P n u]
  exact (V19CHVFullSpaceNode.finishRewind_branch rows₀ η ηpos ηupper y a ρ).symm

/-- The actual padded Record outcome and its fine Rewind branch yield
the native completed switch after tracing the occupied row register. -/
theorem padded_switch_branch (u : Rest (Slot P m k p q) (depth P n)) (z : Bits (k₀+1))
    (a : (V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper z).Path) {r : ℕ} (ρ : JointOperator d r) :
    nativeMarginal P n (applyKraus (fun (_ : Fin ((V19CHVFullSpaceNode.rewind rows₀ η ηpos ηupper z).instrument.rank a)) =>
      withRef r (paddedFineRewind P n η z a)) (applyKraus (fun i => withRef r (paddedRecord P n η ηpos ηupper (some z) i))
        (nativeInput P n u ρ))) =
      (V19CHVFullSpaceNode.finishRow rows₀ (V19CHVFullSpaceNode.switch rows₀ η ηpos ηupper)).instrument.branch ⟨some z,a⟩ ρ :=
  native_switch_branch P n u η ηpos ηupper z a (paddedRecord P n η ηpos ηupper (some z))
    (fun _ => paddedFineRewind P n η z a) (paddedRecord_injection P n η ηpos ηupper u (some z))
    (paddedFineRewind_injection P n η ηpos ηupper u z a) ρ

theorem padded_record_abort (u : Rest (Slot P m k p q) (depth P n)) {r : ℕ} (ρ : JointOperator d r) :
    nativeMarginal P n (applyKraus (fun i => withRef r (paddedRecord P n η ηpos ηupper none i))
      (nativeInput P n u ρ)) =
      (V19CHVFullSpaceNode.finishRow rows₀ (V19CHVFullSpaceNode.switch rows₀ η ηpos ηupper)).instrument.branch ⟨none,()⟩ ρ :=
  native_record_abort P n u η ηpos ηupper (paddedRecord P n η ηpos ηupper none)
    (paddedRecord_injection P n η ηpos ηupper u none) ρ

end Padded

end
end OwfCommit.V19CHVBranchTransport
