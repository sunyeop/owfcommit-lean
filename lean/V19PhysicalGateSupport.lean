import V19CanonicalFlagCoordinates
import V19FiniteGateSet
import V19QubitSubspace

/-! Fixed-alphabet instructions preserve a prefix of the physical basis
when they only change coordinates inside whole low-bit blocks. -/
namespace OwfCommit.V19PhysicalGateSupport
open Matrix SimulatorCost V19FiniteGateSet

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def target {q : ℕ} : Local q → Option (Fin q)
  | .t _ => none
  | .h i | .x i | .cnot _ i _ | .toffoli _ _ i _ _ _ => some i

/-- Besides the input itself, this is the only possible output address of
a column. For Hadamard both addresses may occur. -/
def image {q : ℕ} (g : Local q) (x : Bits q) : Bits q :=
  match g with
  | .t _ => x
  | .h i | .x i => Function.update x i (!x i)
  | .cnot c i _ => Function.update x i (xor (x i) (x c))
  | .toffoli a b i _ _ _ => Function.update x i (xor (x i) (x a && x b))

theorem image_spectator {q : ℕ} (g : Local q) (x : Bits q) (i : Fin q)
    (spectator : target g ≠ some i) : image g x i = x i := by
  cases g <;> simp_all [image, target, Function.update_of_ne, ne_comm]

/-- Constantly many address arithmetic operations per instruction. Wire
indices are big endian, so `q - i` counts the bits in the smallest block
containing both possible values of wire `i`. -/
def blockCheck {q : ℕ} (m : ℕ) (g : Local q) : Bool :=
  match target g with
  | none => true
  | some i => m % 2^(q-i.val) == 0

theorem blockCheck_low {q d t : ℕ} (g : Local q)
    (low : ∀ i, target g = some i → q - i.val ≤ t) : blockCheck (d * 2^t) g = true := by
  unfold blockCheck
  cases h : target g with
  | none => rfl
  | some i =>
    apply beq_iff_eq.mpr
    apply Nat.dvd_iff_mod_eq_zero.mp
    exact (Nat.pow_dvd_pow 2 (low i h)).trans (dvd_mul_left _ _)

theorem blockCheck_power {q k : ℕ} (g : Local q)
    (low : ∀ i, target g = some i → q - i.val ≤ k) : blockCheck (2^k) g = true := by
  simpa only [one_mul] using blockCheck_low (d := 1) g low

private theorem basis_div {p t : ℕ} (x : Bits (p+t)) :
    (basis (p+t) x).val / 2^t = (basis p (fun i => x (Fin.castAdd t i))).val := by
  let high : Bits p := fun i => x (Fin.castAdd t i)
  let low : Bits t := fun i => x (Fin.natAdd p i)
  have parts : Fin.append high low = x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left high low j
    · exact Fin.append_right high low j
  rw [← parts, V19CanonicalFlagCoordinates.basis_append_val]
  rw [Nat.mul_comm (basis p high).val, Nat.mul_add_div (Nat.two_pow_pos t),
    Nat.div_eq_of_lt (basis t low).isLt, Nat.add_zero]
  congr 2
  funext i
  exact (Fin.append_left high low i).symm

private theorem div_eq_of_spectators {q p : ℕ} (x y : Bits q) (pfit : p ≤ q)
    (same : ∀ i : Fin q, i.val < p → x i = y i) :
    (basis q x).val / 2^(q-p) = (basis q y).val / 2^(q-p) := by
  generalize h : q - p = t
  have eq : q = p+t := by omega
  subst q
  rw [basis_div, basis_div]
  congr 2
  funext i
  exact same (Fin.castAdd t i) i.isLt

private theorem spectator_of_div_eq {q p : ℕ} (x y : Bits q) (i : Fin q) (hi : i.val < p)
    (pfit : p ≤ q) (eq : (basis q x).val / 2^(q-p) = (basis q y).val / 2^(q-p)) : x i = y i := by
  generalize h : q - p = t at eq
  have ht : q = p+t := by omega
  subst q
  rw [basis_div,basis_div] at eq
  have prefixes := (basis p).injective (Fin.ext eq)
  exact congrFun prefixes (⟨i.val,hi⟩ : Fin p)

private theorem image_block {q : ℕ} (g : Local q) (i : Fin q) (ht : target g = some i) (x : Bits q) :
    (basis q (image g x)).val / 2^(q-i.val) = (basis q x).val / 2^(q-i.val) :=
  div_eq_of_spectators (image g x) x (Nat.le_of_lt i.isLt) (fun j before =>
    image_spectator g x j (by
      intro eq
      have ij : i = j := Option.some.inj (ht.symm.trans eq)
      subst j
      exact (Nat.lt_irrefl _) before))

theorem blockCheck_image {q m : ℕ} (g : Local q) (checked : blockCheck m g = true)
    (x : Bits q) (valid : (basis q x).val < m) : (basis q (image g x)).val < m := by
  cases ht : target g with
  | none =>
    have eq : image g x = x := funext (fun i => image_spectator g x i (by simp [ht]))
    rwa [eq]
  | some i =>
    have divider : 2^(q-i.val) ∣ m := Nat.dvd_iff_mod_eq_zero.mpr
      (beq_iff_eq.mp (by simpa only [blockCheck,ht] using checked))
    obtain ⟨d, hd⟩ := divider
    have fixed := image_block g i ht x
    have pos := Nat.two_pow_pos (q-i.val)
    rw [hd, Nat.mul_comm (2^(q-i.val)) d] at valid ⊢
    exact (Nat.div_lt_iff_lt_mul pos).mp (fixed ▸ (Nat.div_lt_iff_lt_mul pos).mpr valid)

def controls {q : ℕ} : Local q → List (Fin q)
  | .cnot c _ _ => [c]
  | .toffoli a b _ _ _ _ => [a,b]
  | _ => []

private theorem image_inactive {q : ℕ} (g : Local q) (x : Bits q) (c : Fin q)
    (mem : c ∈ controls g) (off : x c = false) : image g x = x := by
  cases g with
  | h _ | t _ | x _ => simp [controls] at mem
  | cnot a i _ =>
    have eq : c = a := by simpa [controls] using mem
    subst c
    simp [image,off]
  | toffoli a b i _ _ _ =>
    have eq : c = a ∨ c = b := by simpa [controls] using mem
    rcases eq with rfl | rfl <;> simp [image,off]

/-- A controlled gate may still be safe when the last block is partial.
One inactive higher-order control disables it on that entire block.
Only the leading address of the partial block is decoded. -/
def controlBlockCheck {q : ℕ} (m : ℕ) (g : Local q) : Bool :=
  blockCheck m g || match target g with
  | none => true
  | some i =>
    let width := 2^(q-i.val)
    let start := m / width * width
    if fit : start < 2^q then
      let bits := (basis q).symm ⟨start,fit⟩
      (controls g).any (fun c => decide (c.val < i.val) && !bits c)
    else false

theorem controlBlockCheck_image {q m : ℕ} (g : Local q) (checked : controlBlockCheck m g = true)
    (x : Bits q) (valid : (basis q x).val < m) : (basis q (image g x)).val < m := by
  by_cases align : blockCheck m g = true
  · exact blockCheck_image g align x valid
  have rejected : blockCheck m g = false := Bool.eq_false_iff.mpr align
  unfold controlBlockCheck at checked
  rw [rejected,Bool.false_or] at checked
  cases ht : target g with
  | none => exact (align (by simp [blockCheck,ht])).elim
  | some i =>
    let width := 2^(q-i.val)
    let start := m / width * width
    have bound : start ≤ m := Nat.div_mul_le_self m width
    rw [ht] at checked
    change (if h : start < 2^q then (controls g).any
      (fun c => decide (c.val < i.val) && !(basis q).symm ⟨start,h⟩ c) else false) = true at checked
    by_cases fit : start < 2^q
    case neg => simp [fit] at checked
    rw [dite_eq_left fit] at checked
    let base := (basis q).symm ⟨start,fit⟩
    obtain ⟨c, mem, off⟩ := List.any_eq_true.mp checked
    have hi : c.val < i.val := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp off).1
    have hoff : base c = false := by
      have bit : Bool.not (base c) = true := ((Bool.and_eq_true _ _).mp off).2
      cases he : base c <;> simp_all
    have pos : 0 < width := Nat.two_pow_pos _
    have fixed := image_block g i ht x
    by_cases earlier : (basis q x).val / width < m / width
    · have lower : (basis q (image g x)).val / width < m / width := fixed ▸ earlier
      exact ((Nat.div_lt_iff_lt_mul pos).mp lower).trans_le bound
    · have eq : (basis q x).val / width = m / width :=
        Nat.le_antisymm (Nat.div_le_div_right valid.le) (Nat.le_of_not_gt earlier)
      have div : (basis q x).val / width = (basis q base).val / width := by
        rw [show (basis q base).val = start by simp [base]]
        dsimp only [start]
        rw [Nat.mul_div_cancel _ pos]
        exact eq
      have spectator := spectator_of_div_eq x base c hi i.isLt.le div
      rwa [image_inactive g x c mem (spectator.trans hoff)]

/-- Optional stronger check for private-wire gates. This checks one
candidate output per valid column, using the actual control bits. -/
def columnCheck {q m : ℕ} (fit : m ≤ 2^q) (g : Local q) : Bool :=
  (List.finRange m).all (fun j => decide ((basis q (image g ((basis q).symm (Fin.castLEEmb fit j)))).val < m))

theorem columnCheck_iff {q m : ℕ} (fit : m ≤ 2^q) (g : Local q) :
    columnCheck fit g = true ↔ ∀ x : Bits q, (basis q x).val < m → (basis q (image g x)).val < m := by
  constructor
  · intro checked x hx
    have h := (List.all_eq_true.mp checked) ⟨(basis q x).val,hx⟩ (List.mem_finRange _)
    have eq : Fin.castLEEmb fit ⟨(basis q x).val,hx⟩ = basis q x := Fin.ext rfl
    simpa only [eq, Equiv.symm_apply_apply, decide_eq_true_eq] using h
  · intro closed
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    apply closed
    rw [Equiv.apply_symm_apply]
    exact j.isLt

noncomputable section

/-- Entries below the valid output prefix vanish on every valid column. -/
def Preserves {q : ℕ} (m : ℕ) (U : Operator (2^q)) : Prop :=
  ∀ a j, m ≤ a.val → j.val < m → U a j = 0

private theorem entry_zero {q : ℕ} (g : Local q) (inverse : Bool) (y x : Bits q)
    (different : y ≠ x) (differentImage : y ≠ image g x) :
    step (stepOf g inverse) (basis q y) (basis q x) = 0 := by
  cases g with
  | h i =>
    have fails : ¬ ∀ j : {j : Fin q // j ≠ i}, y j.val = x j.val := by
      intro same
      by_cases hi : y i = x i
      · apply different
        funext j
        by_cases eq : j = i
        · simpa only [eq] using hi
        · exact same ⟨j,eq⟩
      · apply differentImage
        funext j
        by_cases eq : j = i
        · subst j
          have flip : y i = !x i := by cases hy : y i <;> cases hx : x i <;> simp_all
          simpa [image] using flip
        · rw [image_spectator _ _ _ (by simpa [target,ne_comm] using eq)]
          exact same ⟨j,eq⟩
    cases inverse <;>
      simp only [step_forward,step_inverse,Local.denote,hadamard_adjoint,h_entry,fails,ite_false]
  | t i =>
    cases inverse
    · simp only [step_forward,Local.denote,t_entry,different,ite_false]
    · simp only [step_inverse,Local.denote,t_adjoint_entry,different,ite_false]
  | x i =>
    cases inverse <;>
      simp only [step_forward,step_inverse,show (Local.x i).denote = reversible (xToggle i) from rfl,
        reversible_adjoint] <;>
      simpa [reversible_entry,xToggle,V19SZKPhaseToggle.Toggle.apply,V19SZKPhaseToggle.update,image,
        differentImage]
  | cnot c i distinct =>
    cases inverse <;>
      simp only [step_forward,step_inverse,show (Local.cnot c i distinct).denote = reversible (cxToggle c i distinct) from rfl,
        reversible_adjoint] <;>
      simpa [reversible_entry,cxToggle,V19SZKPhaseToggle.Toggle.apply,V19SZKPhaseToggle.update,image,
        differentImage]
  | toffoli a b i ab ai bi =>
    cases inverse <;>
      simp only [step_forward,step_inverse,
        show (Local.toffoli a b i ab ai bi).denote = reversible (ccxToggle a b i ai bi) from rfl,
        reversible_adjoint] <;>
      simpa [reversible_entry,ccxToggle,V19SZKPhaseToggle.Toggle.apply,V19SZKPhaseToggle.update,image,
        differentImage]

theorem step_preserves {q m : ℕ} (g : Local q) (inverse : Bool)
    (closed : ∀ x : Bits q, (basis q x).val < m → (basis q (image g x)).val < m) :
    Preserves m (step (stepOf g inverse)) := by
  intro a j ha hj
  obtain ⟨y,rfl⟩ := (basis q).surjective a
  obtain ⟨x,rfl⟩ := (basis q).surjective j
  exact entry_zero g inverse y x (fun eq => (not_lt_of_ge ha) (eq ▸ hj))
    (fun eq => (not_lt_of_ge ha) (eq ▸ closed x hj))

private theorem image_nonzero_of_move {q : ℕ} (g : Local q) (inverse : Bool) (x : Bits q)
    (move : image g x ≠ x) : step (stepOf g inverse) (basis q (image g x)) (basis q x) ≠ 0 := by
  cases g with
  | h i =>
    have fixed : ∀ j : {j : Fin q // j ≠ i}, image (.h i) x j.val = x j.val :=
      fun j => image_spectator _ _ _ (by simpa [target,ne_comm] using j.property)
    have s : invSqrtTwo ≠ 0 := by
      unfold invSqrtTwo
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    cases inverse <;> simp only [step_forward,step_inverse,Local.denote,hadamard_adjoint,h_entry] <;>
      rw [ite_eq_left fixed] <;> unfold hMatrix <;> split <;> simp [s]
  | t _ => exact (move rfl).elim
  | x i =>
    cases inverse <;>
      simp only [step_forward,step_inverse,show (Local.x i).denote = reversible (xToggle i) from rfl,
        reversible_adjoint] <;>
      simp [reversible_entry,xToggle,V19SZKPhaseToggle.Toggle.apply,V19SZKPhaseToggle.update,image]
  | cnot c i distinct =>
    cases inverse <;>
      simp only [step_forward,step_inverse,show (Local.cnot c i distinct).denote = reversible (cxToggle c i distinct) from rfl,
        reversible_adjoint] <;>
      simp [reversible_entry,cxToggle,V19SZKPhaseToggle.Toggle.apply,V19SZKPhaseToggle.update,image]
  | toffoli a b i ab ai bi =>
    cases inverse <;>
      simp only [step_forward,step_inverse,
        show (Local.toffoli a b i ab ai bi).denote = reversible (ccxToggle a b i ai bi) from rfl,
        reversible_adjoint] <;>
      simp [reversible_entry,ccxToggle,V19SZKPhaseToggle.Toggle.apply,V19SZKPhaseToggle.update,image]

theorem columnCheck_exact {q m : ℕ} (fit : m ≤ 2^q) (g : Local q) (inverse : Bool) :
    columnCheck fit g = true ↔ Preserves m (step (stepOf g inverse)) := by
  rw [columnCheck_iff]
  refine ⟨step_preserves g inverse, ?_⟩
  intro closed x inside
  by_contra! outside
  have move : image g x ≠ x := by
    intro eq
    rw [eq] at outside
    exact (Nat.not_lt_of_ge outside) inside
  exact image_nonzero_of_move g inverse x move (closed _ _ outside inside)

theorem run_support {q m : ℕ} (word : List (Step gates (2^q)))
    (checked : ∀ s ∈ word, Preserves m (step s)) : Preserves m (run word) := by
  induction word with
  | nil =>
    intro a j ha hj
    have ne : a ≠ j := fun eq => (not_lt_of_ge ha) (eq ▸ hj)
    simp [run, ne]
  | cons head tail ih =>
    intro a j ha hj
    have later := ih (fun s mem => checked s (List.mem_cons_of_mem _ mem))
    rw [run, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases inside : i.val < m
    · rw [later a i ha inside, zero_mul]
    · rw [checked head List.mem_cons_self i j (Nat.le_of_not_gt inside) hj, mul_zero]

private theorem mul_inclusion {q m e : ℕ} (fit : m ≤ 2^q) (U : Matrix (Fin e) (Fin (2^q)) ℂ)
    (a : Fin e) (j : Fin m) :
    (U * V19QubitSubspace.inclusion fit) a j = U a (Fin.castLEEmb fit j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (Fin.castLEEmb fit j) (Finset.mem_univ _)];
  · simp [V19QubitSubspace.entry]
  · intro i _ ne
    have diff : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
    simp [V19QubitSubspace.entry,diff]

private theorem inclusion_mul {q m e : ℕ} (fit : m ≤ 2^q) (M : Matrix (Fin m) (Fin e) ℂ)
    (a : Fin (2^q)) (j : Fin e) :
    (V19QubitSubspace.inclusion fit * M) a j = if ha : a.val < m then M ⟨a.val,ha⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split
  · rename_i ha
    rw [Finset.sum_eq_single_of_mem (⟨a.val,ha⟩ : Fin m) (Finset.mem_univ _)]
    · simp [V19QubitSubspace.entry]
    · intro i _ ne
      have diff : a.val ≠ i.val := fun eq => ne (Fin.ext eq.symm)
      simp [V19QubitSubspace.entry,diff]
  · rename_i ha
    apply Finset.sum_eq_zero
    intro i _
    have diff : a.val ≠ i.val := fun eq => ha (eq.symm ▸ i.isLt)
    simp [V19QubitSubspace.entry,diff]

private theorem adjoint_mul {q m : ℕ} (fit : m ≤ 2^q) (U : Operator (2^q))
    (i : Fin m) (j : Fin (2^q)) :
    ((V19QubitSubspace.inclusion fit)ᴴ * U) i j = U (Fin.castLEEmb fit i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (Fin.castLEEmb fit i) (Finset.mem_univ _)]
  · simp [Matrix.conjTranspose_apply, V19QubitSubspace.entry]
  · intro a _ ne
    have diff : a.val ≠ i.val := fun eq => ne (Fin.ext eq)
    simp [Matrix.conjTranspose_apply, V19QubitSubspace.entry,diff]

theorem preserves_iff {q m : ℕ} (fit : m ≤ 2^q) (U : Operator (2^q)) :
    Preserves m U ↔
      U * V19QubitSubspace.inclusion fit = V19QubitSubspace.inclusion fit *
        ((V19QubitSubspace.inclusion fit)ᴴ * U * V19QubitSubspace.inclusion fit) := by
  constructor
  · intro preserved
    ext a j : 1
    rw [mul_inclusion, inclusion_mul]
    split
    · rename_i ha
      rw [mul_inclusion, adjoint_mul]
      exact congrArg (fun i => U i (Fin.castLEEmb fit j)) (Fin.ext rfl)
    · rename_i ha
      exact preserved a (Fin.castLEEmb fit j) (Nat.le_of_not_gt ha) j.isLt
  · intro eq a j ha hj
    have h := congrArg (fun M : RewindCircuit.Rect m (2^q) => M a ⟨j.val,hj⟩) eq
    rw [mul_inclusion, inclusion_mul, dite_eq_right (not_lt_of_ge ha)] at h
    simpa only [show Fin.castLEEmb fit (⟨j.val,hj⟩ : Fin m) = j from Fin.ext rfl] using h

theorem run_preserves {q m : ℕ} (fit : m ≤ 2^q) (word : List (Step gates (2^q)))
    (checked : ∀ s ∈ word, Preserves m (step s)) :
    run word * V19QubitSubspace.inclusion fit = V19QubitSubspace.inclusion fit *
      ((V19QubitSubspace.inclusion fit)ᴴ * run word * V19QubitSubspace.inclusion fit) :=
  (preserves_iff fit (run word)).mp (run_support word checked)

def stepBlockCheck {q : ℕ} (m : ℕ) (s : Step gates (2^q)) : Bool :=
  blockCheck m s.1.command

def stepControlBlockCheck {q : ℕ} (m : ℕ) (s : Step gates (2^q)) : Bool :=
  controlBlockCheck m s.1.command

theorem stepBlockCheck_sound {q m : ℕ} (s : Step gates (2^q))
    (checked : stepBlockCheck m s = true) : Preserves m (step s) := by
  obtain ⟨⟨width,dim,g⟩,inverse⟩ := s
  obtain rfl : width = q := Nat.pow_right_injective (by decide : 1 < 2) dim
  exact step_preserves g inverse (blockCheck_image g checked)

theorem stepControlBlockCheck_sound {q m : ℕ} (s : Step gates (2^q))
    (checked : stepControlBlockCheck m s = true) : Preserves m (step s) := by
  obtain ⟨⟨width,dim,g⟩,inverse⟩ := s
  obtain rfl : width = q := Nat.pow_right_injective (by decide : 1 < 2) dim
  exact step_preserves g inverse (controlBlockCheck_image g checked)

theorem run_blockCheck {q m : ℕ} (fit : m ≤ 2^q) (word : List (Step gates (2^q)))
    (checked : word.all (stepBlockCheck m) = true) :
    run word * V19QubitSubspace.inclusion fit = V19QubitSubspace.inclusion fit *
      ((V19QubitSubspace.inclusion fit)ᴴ * run word * V19QubitSubspace.inclusion fit) :=
  run_preserves fit word (fun s mem => stepBlockCheck_sound s (List.all_eq_true.mp checked s mem))

theorem run_controlBlockCheck {q m : ℕ} (fit : m ≤ 2^q) (word : List (Step gates (2^q)))
    (checked : word.all (stepControlBlockCheck m) = true) :
    run word * V19QubitSubspace.inclusion fit = V19QubitSubspace.inclusion fit *
      ((V19QubitSubspace.inclusion fit)ᴴ * run word * V19QubitSubspace.inclusion fit) :=
  run_preserves fit word (fun s mem => stepControlBlockCheck_sound s (List.all_eq_true.mp checked s mem))

end

/-- Decode the raw stream and reject at the first gate that fails the
chosen local check. Both directions of a step have the same support. -/
def validate {q : ℕ} (check : Local q → Bool) : List RawStep → Option (List (Step gates (2^q)))
  | [] => some []
  | s :: tail => do
    let g ← decode q s.gate
    if check g then
      let rest ← validate check tail
      some (stepOf g s.inverse :: rest)
    else none

theorem validate_decode {q : ℕ} (check : Local q → Bool) (input : List RawStep)
    (word : List (Step gates (2^q))) (checked : validate check input = some word) :
    input.mapM (decodeStep q) = some word := by
  induction input generalizing word with
  | nil => simpa [validate] using checked
  | cons s tail ih =>
    cases decoded : decode q s.gate with
    | none => simp [validate,decoded] at checked
    | some g =>
      cases h : check g with
      | false => simp [validate,decoded,h] at checked
      | true =>
        cases ht : validate check tail with
        | none => simp [validate,decoded,ht] at checked
        | some rest =>
          have tailDecoded := ih rest ht
          simp [validate,decoded,h,ht] at checked
          subst word
          rw [List.mapM_cons, show decodeStep q s = some (stepOf g s.inverse) by simp [decodeStep,decoded]]
          change (tail.mapM (decodeStep q)).bind _ = _
          rw [tailDecoded]
          rfl

noncomputable section

theorem validate_preserves {q m : ℕ} (fit : m ≤ 2^q) (check : Local q → Bool)
    (sound : ∀ g, check g = true → ∀ x : Bits q, (basis q x).val < m → (basis q (image g x)).val < m)
    (input : List RawStep) (word : List (Step gates (2^q))) (checked : validate check input = some word) :
    run word * V19QubitSubspace.inclusion fit = V19QubitSubspace.inclusion fit *
      ((V19QubitSubspace.inclusion fit)ᴴ * run word * V19QubitSubspace.inclusion fit) := by
  apply run_preserves fit word
  induction input generalizing word with
  | nil =>
    simp [validate] at checked
    subst word
    simp
  | cons s tail ih =>
    cases decoded : decode q s.gate with
    | none => simp [validate,decoded] at checked
    | some g =>
      cases h : check g with
      | false => simp [validate,decoded,h] at checked
      | true =>
        cases ht : validate check tail with
        | none => simp [validate,decoded,ht] at checked
        | some rest =>
          simp [validate,decoded,h,ht] at checked
          subst word
          intro step mem
          rcases List.mem_cons.mp mem with eq | later
          · subst step
            exact step_preserves g s.inverse (sound g h)
          · exact ih rest ht step later

end
end OwfCommit.V19PhysicalGateSupport
