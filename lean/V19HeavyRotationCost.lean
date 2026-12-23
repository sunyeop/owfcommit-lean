import V19HeavySlotRotation
import V19PublicModelSchedule

/-! Compile one hidden advance as adjacent-slot SWAPs of individual wires.
The front trial and its decoder stay at physical slot zero. -/
namespace OwfCommit.V19HeavyRotationCost

open Matrix ClassicalInteraction Filter

abbrev Wire (W k : ℕ) := Fin W × Fin k
abbrev Swap (W k : ℕ) := Wire W k × Wire W k

private def layer {W : ℕ} (k : ℕ) (a b : Fin W) : List (Swap W k) :=
  (List.finRange k).map fun q => ((a,q),(b,q))

private def initialLayers (W k : ℕ) : (j : ℕ) → j < W → List (Swap W k)
  | 0, _ => []
  | j+1, lt => initialLayers W k j (by omega) ++ layer k ⟨j,by omega⟩ ⟨j+1,lt⟩

/-- The chronological word of two-qubit gate instructions. -/
def code (W k : ℕ) : List (Swap W k) :=
  if live : 0 < W then initialLayers W k (W-1) (by omega) else []

private theorem initialLayers_length (W k j : ℕ) (lt : j < W) : (initialLayers W k j lt).length = j*k := by
  induction j with
  | zero => simp [initialLayers]
  | succ j ih => simp [initialLayers,layer,ih,Nat.succ_mul]

theorem code_length (W k : ℕ) : (code W k).length = (W-1)*k := by
  by_cases h : 0 < W
  · simp [code,h,initialLayers_length]
  · have : W = 0 := by omega
    simp [code,this]

/-- An output wire reads its input wire from the composed transpositions. -/
def source {W k : ℕ} : List (Swap W k) → Equiv.Perm (Wire W k)
  | [] => Equiv.refl _
  | (a,b)::rest => (source rest).trans (Equiv.swap a b)

theorem source_append {W k : ℕ} (a b : List (Swap W k)) :
    source (a++b) = (source b).trans (source a) := by
  induction a with
  | nil => simp [source]
  | cons ab a ih =>
    obtain ⟨a',b'⟩ := ab
    apply Equiv.ext
    intro q
    simp only [List.cons_append,source,ih,Equiv.trans_apply]

private theorem swap_wire {W k : ℕ} (a b i : Fin W) (p q : Fin k) :
    Equiv.swap (a,q) (b,q) (i,p) = (if p = q then Equiv.swap a b i else i,p) := by
  by_cases h : p = q
  · subst p
    simp [Equiv.swap_apply_def,Prod.mk.injEq,apply_ite (fun j : Fin W => (j,q))]
  · simp [Equiv.swap_apply_def,Prod.mk.injEq,h]

private theorem layer_list {W k : ℕ} (a b i : Fin W) (p : Fin k) (bits : List (Fin k)) (nd : bits.Nodup) :
    source (bits.map fun q => ((a,q),(b,q))) (i,p) =
      (if p ∈ bits then Equiv.swap a b i else i,p) := by
  induction bits with
  | nil => simp [source]
  | cons q bits ih =>
    have pair := List.nodup_cons.mp nd
    rw [List.map_cons,source,Equiv.trans_apply,ih pair.2,swap_wire]
    by_cases h : p = q
    · subst q; simp [pair.1]
    · simp [h]

private theorem layer_source {W k : ℕ} (a b i : Fin W) (p : Fin k) :
    source (layer k a b) (i,p) = (Equiv.swap a b i,p) := by
  rw [layer,layer_list a b i p _ (List.nodup_finRange k),ite_eq_left (List.mem_finRange p)]

private def moved {W : ℕ} (j : ℕ) (lt : j < W) (i : Fin W) : Fin W :=
  if h : i.val < j then ⟨i.val+1,by omega⟩ else if i.val = j then ⟨0,by omega⟩ else i

private theorem initialLayers_source (W k j : ℕ) (lt : j < W) (i : Fin W) (p : Fin k) :
    source (initialLayers W k j lt) (i,p) = (moved j lt i,p) := by
  induction j generalizing i with
  | zero =>
    simp only [initialLayers,source,Equiv.refl_apply,moved,not_lt_zero,dite_false,Prod.mk.injEq,and_true]
    split
    · next h => exact Fin.ext h
    · rfl
  | succ j ih =>
    rw [initialLayers,source_append,Equiv.trans_apply,layer_source,ih]
    by_cases low : i.val = j
    · have eq : i = (⟨j,Nat.lt_of_succ_lt lt⟩ : Fin W) := Fin.ext low
      rw [eq,Equiv.swap_apply_left]
      simp [moved]
    · by_cases high : i.val = j+1
      · have eq : i = (⟨j+1,lt⟩ : Fin W) := Fin.ext high
        rw [eq,Equiv.swap_apply_right]
        simp [moved]
      · have l : i ≠ (⟨j,by omega⟩ : Fin W) := fun eq => low (congrArg Fin.val eq)
        have h : i ≠ (⟨j+1,lt⟩ : Fin W) := fun eq => high (congrArg Fin.val eq)
        have same : i.val < j+1 ↔ i.val < j := by omega
        rw [Equiv.swap_apply_of_ne_of_ne l h]
        simp [moved,low,high,same]

theorem code_source (W k : ℕ) [NeZero W] (i : Fin W) (p : Fin k) :
    source (code W k) (i,p) = (finRotate W i,p) := by
  have h : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  rw [code,dite_eq_left h,initialLayers_source]
  apply congrArg (fun j : Fin W => (j,p))
  have rot : (finRotate W i).val = (i.val+1)%W := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.add_mod_mod]
  by_cases before : i.val < W-1
  · apply Fin.ext
    rw [moved,dite_eq_left before,rot,Nat.mod_eq_of_lt (by omega : i.val+1 < W)]
  · have last : i.val = W-1 := by omega
    apply Fin.ext
    rw [moved,dite_eq_right before,ite_eq_left last,rot,show i.val+1 = W by omega,Nat.mod_self]

section Backend

noncomputable section

abbrev BitRegister (d W k r : ℕ) := Fin d × ((Wire W k → Bool) × Fin r)
abbrev bitDim (d W k r : ℕ) := Fintype.card (BitRegister d W k r)

variable (d W k r : ℕ)

/-- The memory and reference are spectators. Only the explicitly addressed
workspace wires are permuted. -/
def basis (σ : Equiv.Perm (Wire W k)) : Equiv.Perm (BitRegister d W k r) where
  toFun p := (p.1,p.2.1 ∘ σ,p.2.2)
  invFun p := (p.1,p.2.1 ∘ σ.symm,p.2.2)
  left_inv := by rintro ⟨a,s,u⟩; simp [Function.comp_def]
  right_inv := by rintro ⟨a,s,u⟩; simp [Function.comp_def]

private abbrev pack := Fintype.equivFin (BitRegister d W k r)

private def packed (σ : Equiv.Perm (Wire W k)) : Equiv.Perm (Fin (bitDim d W k r)) :=
  (pack d W k r).symm.trans ((basis d W k r σ).trans (pack d W k r))

private theorem packed_trans (σ τ : Equiv.Perm (Wire W k)) :
    packed d W k r (τ.trans σ) = (packed d W k r σ).trans (packed d W k r τ) := by
  apply Equiv.ext
  intro a
  simp only [packed,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def wireMatrix (σ : Equiv.Perm (Wire W k)) : Operator (bitDim d W k r) :=
  Equiv.Perm.permMatrix ℂ (packed d W k r σ).symm

private theorem wireMatrix_trans (σ τ : Equiv.Perm (Wire W k)) :
    wireMatrix d W k r (τ.trans σ) = wireMatrix d W k r τ * wireMatrix d W k r σ := by
  unfold wireMatrix
  rw [packed_trans]
  exact Matrix.permMatrix_mul (packed d W k r σ).symm (packed d W k r τ).symm

private theorem wireMatrix_refl : wireMatrix d W k r (Equiv.refl _) = 1 := by
  have eq : packed d W k r (Equiv.refl _) = Equiv.refl _ := by
    apply Equiv.ext
    intro a
    obtain ⟨⟨i,p,z⟩,rfl⟩ := (pack d W k r).surjective a
    simp only [packed,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
    rfl
  unfold wireMatrix
  rw [eq,Equiv.refl_symm]
  exact Matrix.permMatrix_one

private theorem matrix_entry (σ : Equiv.Perm (Wire W k)) (a b : BitRegister d W k r) :
    wireMatrix d W k r σ (pack d W k r a) (pack d W k r b) =
      if a = basis d W k r σ b then 1 else 0 := by
  have eq : (packed d W k r σ).symm (pack d W k r a) = pack d W k r b ↔ a = basis d W k r σ b := by
    rw [Equiv.symm_apply_eq]
    simp only [packed,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  simp [wireMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,eq]

/-- The elementary SWAP's usual computational-basis matrix on the named
pair of wires. This is the only gate denotation the backend must supply. -/
def swapMatrix (q : Swap W k) : Operator (bitDim d W k r) :=
  wireMatrix d W k r (Equiv.swap q.1 q.2)

theorem swapMatrix_entry (q : Swap W k) (a b : BitRegister d W k r) :
    swapMatrix d W k r q (pack d W k r a) (pack d W k r b) =
      if a = (b.1,b.2.1 ∘ Equiv.swap q.1 q.2,b.2.2) then 1 else 0 :=
  matrix_entry d W k r (Equiv.swap q.1 q.2) a b

open SimulatorCost

variable {G : GateSet} (op : Swap W k → G.Instruction (bitDim d W k r))

/-- Translate wire pairs to instructions of the fixed gate backend. -/
def program (word : List (Swap W k)) : List (Step G (bitDim d W k r)) :=
  word.map fun q => (op q,false)

theorem program_length (word : List (Swap W k)) : (program d W k r op word).length = word.length :=
  List.length_map ..

theorem run_program (primitive : ∀ q, (G.gate (op q)).val = swapMatrix d W k r q) (word : List (Swap W k)) :
    run (program d W k r op word) = wireMatrix d W k r (source word) := by
  induction word with
  | nil => exact (wireMatrix_refl d W k r).symm
  | cons q qs ih =>
    obtain ⟨a,b⟩ := q
    simp only [program,List.map_cons,run,step,Bool.false_eq_true,ite_false,source] at *
    rw [ih,primitive,swapMatrix,wireMatrix_trans]

end
end Backend

section Encoded

noncomputable section

open V19HeavySlotRotation (advanceGate)
open V19RetainedWorkspace (Register Work dim)

variable {X : Type} [Fintype X] {d : ℕ} (J : Instrument X d) (W k r : ℕ)

/-- Standard binary embedding into a power-of-two workspace, including
arbitrary finite outcome spaces whose original sizes are not powers of two. -/
def binaryLayout (fit : InstrumentDilation.workspace J ≤ 2^k) : Work J ↪ Bits k :=
  (Fin.castLEEmb fit).trans (PermutationDecoder.binary k).symm.toEmbedding

def workspaceQubits : ℕ := Nat.clog 2 (InstrumentDilation.workspace J)

def standardLayout : Work J ↪ Bits (workspaceQubits J) :=
  binaryLayout J _ (Nat.le_pow_clog (b := 2) (by decide) _)

variable (layout : Work J ↪ Bits k)

/-- Convert each occupied workspace label to its own block of qubit values. -/
def encode (x : Register J W r) : BitRegister d W k r :=
  (x.1,fun q => layout (x.2.1 q.1) q.2,x.2.2)

theorem encode_injective : Function.Injective (encode J W k r layout) := by
  rintro ⟨a,p,z⟩ ⟨b,q,t⟩ h
  simp only [encode,Prod.mk.injEq] at h ⊢
  refine ⟨h.1,?_,h.2.2⟩
  funext i
  apply layout.injective
  funext j
  exact congrFun h.2.1 (i,j)

private abbrev slotWires (σ : Equiv.Perm (Fin W)) : Equiv.Perm (Wire W k) :=
  σ.prodCongr (Equiv.refl (Fin k))

private theorem encode_basis (σ : Equiv.Perm (Fin W)) (a : Register J W r) :
    encode J W k r layout (V19HeavySlotRotation.basis J W r σ a) =
      basis d W k r (slotWires W k σ) (encode J W k r layout a) := rfl

private abbrev nativePack := Fintype.equivFin (Register J W r)

/-- Native amplitudes are embedded into the chosen computational basis. -/
def encodeIndex : Fin (dim J W r) ↪ Fin (bitDim d W k r) :=
  ⟨fun j => pack d W k r (encode J W k r layout ((nativePack J W r).symm j)),
    (pack d W k r).injective.comp ((encode_injective J W k r layout).comp (nativePack J W r).symm.injective)⟩

variable [NeZero W]

open SimulatorCost
variable {G : GateSet} (op : Swap W k → G.Instruction (bitDim d W k r))
  (primitive : ∀ q, (G.gate (op q)).val = swapMatrix d W k r q)

include primitive in
/-- A complete advance sends every code basis vector to the encoded native
rotation, including when its slots are correlated with the spectators. -/
theorem run_advance_entry (a : BitRegister d W k r) (b : Register J W r) :
    run (program d W k r op (code W k)) (pack d W k r a)
      (encodeIndex J W k r layout (nativePack J W r b)) =
      if a = encode J W k r layout (V19HeavySlotRotation.basis J W r (finRotate W) b) then 1 else 0 := by
  have rotation : source (code W k) = slotWires W k (finRotate W) := by
    apply Equiv.ext
    rintro ⟨i,p⟩
    exact code_source W k i p
  rw [run_program d W k r op primitive,rotation]
  simp only [encodeIndex,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply]
  rw [matrix_entry,encode_basis]

include primitive in
/-- The generated gate word restricts exactly to the original native
advance matrix. Its basis-column law also shows no leakage into padding. -/
theorem run_advance :
    (run (program d W k r op (code W k))).submatrix
        (encodeIndex J W k r layout) (encodeIndex J W k r layout) =
      (advanceGate J W r : Operator (dim J W r)) := by
  ext i j : 1
  obtain ⟨a,rfl⟩ := (nativePack J W r).surjective i
  obtain ⟨b,rfl⟩ := (nativePack J W r).surjective j
  have row : encodeIndex J W k r layout (nativePack J W r a) = pack d W k r (encode J W k r layout a) := by
    simp only [encodeIndex,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply]
  rw [Matrix.submatrix_apply,row,run_advance_entry J W k r layout op primitive,advanceGate,
    V19HeavySlotRotation.rearrangeGate_entry]
  have same : encode J W k r layout a =
      encode J W k r layout (V19HeavySlotRotation.basis J W r (finRotate W) b) ↔
      V19HeavySlotRotation.basis J W r (finRotate W).symm a = b :=
    (encode_injective J W k r layout).eq_iff.trans
      ((V19HeavySlotRotation.basis J W r (finRotate W)).symm_apply_eq).symm
  simp only [same]

end
end Encoded

section Cost

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : V19PublicKey.Index F) (f : FunctionFamily d)
  (accuracy : ℕ) (width : ℕ → ℕ)

/-- A whole source recorder can advance at most once per continuing cycle.
Both the actual root and source schedules allow polynomially many SWAPs
when each slot's number of qubits is polynomial. -/
theorem schedule_polynomial (hashWidth : ∃ c k : ℕ, ∀ n, F.input n ≤ c*(n+1)^k)
    (slotWidth : ∃ c k : ℕ, ∀ n, width n ≤ c*(n+1)^k) : ∃ degree : ℕ, ∀ᶠ n in atTop,
    (V19PublicModelSchedule.trials I f n accuracy) *
      (code (V19PublicModelSchedule.trials I f n accuracy) (width n)).length ≤ (n+1)^degree ∧
    (V19PublicModelSchedule.stops I f n accuracy) *
      (code (V19PublicModelSchedule.stops I f n accuracy) (width n)).length ≤ (n+1)^degree := by
  obtain ⟨l,h⟩ := V19PublicModelSchedule.polynomial I f hashWidth accuracy
  obtain ⟨c,b,hw⟩ := slotWidth
  refine ⟨l+(l+(b+1)),?_⟩
  filter_upwards [h,eventually_ge_atTop c] with n clocks large
  have widthLe : width n ≤ (n+1)^(b+1) := (hw n).trans (by
    rw [pow_succ,mul_comm c]; exact Nat.mul_le_mul_left _ (large.trans (Nat.le_succ n)))
  have bound (N : ℕ) (nLe : N ≤ (n+1)^l) : N*(code N (width n)).length ≤ (n+1)^(l+(l+(b+1))) := by
    rw [code_length,pow_add,pow_add]
    exact Nat.mul_le_mul nLe (Nat.mul_le_mul ((Nat.sub_le N 1).trans nLe) widthLe)
  have trial : V19PublicModelSchedule.trials I f n accuracy ≤ (n+1)^l := by
    have positive : 0 < (V19OrderedPublic.publicCount I f n)^2 * V19OrderedPublic.repetitionCount I f n := by
      dsimp [V19OrderedPublic.publicCount,V19OrderedPublic.repetitionCount,V19PendingSelection.padded]
      positivity
    exact (Nat.le_mul_of_pos_left _ positive).trans clocks.1
  exact ⟨bound _ trial,bound _ clocks.2.1⟩

end Cost

end OwfCommit.V19HeavyRotationCost
