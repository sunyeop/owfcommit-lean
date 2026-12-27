import OwfCommit.Arguments.Permutations.PermutationDecoder

/-! A fixed-tape implementation of the bounded permutation sampler. -/

namespace OwfCommit.PermutationTapeMachine

open HamiltonianProtocol PermutationDecoder

abbrev width (h : ℕ) : ℕ := Nat.clog 2 h.factorial
abbrev Trial (h : ℕ) := Bits (width h)

/-- Compare most-significant-bit-first tapes, evaluating all lower bits before
each of the five Boolean operations at the current bit. -/
def compare : {w : ℕ} → Bits w → Bits w → Bool × ℕ
  | 0, _, _ => (true, 0)
  | _ + 1, a, b =>
      let lower := compare (Fin.tail a) (Fin.tail b)
      ((!a 0 && b 0) || ((a 0 == b 0) && lower.1), lower.2 + 5)

@[simp] theorem compare_gates {w : ℕ} (a b : Bits w) : (compare a b).2 = 5*w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [compare, ih, Nat.mul_succ]

private theorem binary_succ (w : ℕ) (a : Bits (w+1)) :
    (binary (w+1) a).val = (binary w (Fin.tail a)).val + 2^w * (if a 0 then 1 else 0) := by
  change (binary w (Fin.tail a)).val + 2^w * (finTwoEquiv.symm (a 0)).val = _
  cases a 0 <;> rfl

theorem compare_correct {w : ℕ} (a b : Bits w) :
    (compare a b).1 = true ↔ (binary w a).val ≤ (binary w b).val := by
  induction w with
  | zero =>
    have ha := (binary 0 a).isLt
    have hb := (binary 0 b).isLt
    simp only [pow_zero] at ha hb
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  | succ w ih =>
    have ha := (binary w (Fin.tail a)).isLt
    have hb := (binary w (Fin.tail b)).isLt
    rw [binary_succ, binary_succ]
    cases h₁ : a 0 <;> cases h₂ : b 0 <;> simp [compare, h₁, h₂, ih] <;> omega

private theorem last_lt_padded (h : ℕ) : h.factorial - 1 < 2^(width h) :=
  (Nat.sub_lt (Nat.factorial_pos _) (by decide : 0 < 1)).trans_le
    (Nat.le_pow_clog Nat.one_lt_two _)

/-- The constant comparison operand is the binary encoding of the largest
accepted rank. This also handles the one-point and exact power-of-two ranges. -/
def limit (h : ℕ) : Trial h :=
  (binary (width h)).symm ⟨h.factorial - 1, last_lt_padded h⟩

theorem accept_correct (h : ℕ) (t : Trial h) :
    (compare t (limit h)).1 = true ↔ (binary (width h) t).val < h.factorial := by
  rw [compare_correct, limit, Equiv.apply_symm_apply]
  have := Nat.factorial_pos h
  change _ ≤ h.factorial - 1 ↔ _
  omega

/-- Hold the selected tape in the second field. Every trial runs the same
comparator and updates all selected tape bits under the first-accept flag. -/
def advanceMetered {h : ℕ} (saved : Bool × Trial h) (t : Trial h) : (Bool × Trial h) × ℕ :=
  let result := compare t (limit h)
  let take := !saved.1 && result.1
  let data := Vector.ofFn fun i => (take && t i) || (!take && saved.2 i)
  ((saved.1 || result.1, fun i => data[i.val]'i.isLt), width h + result.2 + 3 + 4*width h)

def advance {h : ℕ} (saved : Bool × Trial h) (t : Trial h) : Bool × Trial h :=
  (advanceMetered saved t).1

private theorem advance_eq {h : ℕ} (saved : Bool × Trial h) (t : Trial h) :
    advance saved t = if saved.1 then saved else
      if (binary (width h) t).val < h.factorial then (true, t) else saved := by
  obtain ⟨flag, bits⟩ := saved
  by_cases ht : (binary (width h) t).val < h.factorial
  · have valid := (accept_correct h t).2 ht
    cases flag <;> simp [advance, advanceMetered, valid, ht, Vector.getElem_ofFn]
  · have valid : (compare t (limit h)).1 = false :=
      Bool.eq_false_iff.mpr (fun hv => ht ((accept_correct h t).1 hv))
    cases flag <;> simp [advance, advanceMetered, valid, ht, Vector.getElem_ofFn]

def finish (h : ℕ) (saved : Bool × Trial h) : Relabeling h :=
  if saved.1 then
    let k := (binary (width h) saved.2).val
    if valid : k < h.factorial then unrank h ⟨k, valid⟩ else Equiv.refl _
  else Equiv.refl _

/-- Read every supplied trial, retain the first accepted tape, then invoke
the verified rank decoder once. The absent selection uses the identity. -/
def run (h : ℕ) (tapes : List (Trial h)) : Relabeling h :=
  finish h (tapes.foldl advance (false, fun _ => false))

noncomputable def draw (h : ℕ) : ℕ → PMF (List (Trial h))
  | 0 => PMF.pure []
  | trials+1 => (PMF.uniformOfFintype (Trial h)).bind fun t =>
      (draw h trials).map (List.cons t)

private theorem fold_chosen {h : ℕ} (saved : Trial h) (tapes : List (Trial h)) :
    tapes.foldl advance (true, saved) = (true, saved) := by
  induction tapes with
  | nil => rfl
  | cons t ts ih => simpa only [List.foldl_cons, advance_eq, ite_true] using ih

private theorem from_pending (h trials : ℕ) (pending : Trial h) :
    (draw h trials).map (fun tapes => finish h (tapes.foldl advance (false, pending))) =
      fromBits h trials := by
  induction trials with
  | zero => simp [draw, fromBits, finish, PMF.pure_map]
  | succ trials ih =>
    rw [draw, fromBits, PMF.map_bind]
    congr 1
    funext t
    rw [PMF.map_comp]
    by_cases ht : (binary (width h) t).val < h.factorial
    · have hexec : (fun tapes => finish h (tapes.foldl advance (false, pending))) ∘ List.cons t =
          fun _ => unrank h ⟨(binary (width h) t).val, ht⟩ := by
        funext tapes
        simp [advance_eq, ht, fold_chosen, finish]
      rw [hexec, show (fun _ : List (Trial h) => unrank h ⟨_, ht⟩) = Function.const _ _ by rfl,
        PMF.map_const, dite_eq_left ht]
    · simpa [Function.comp_def, advance_eq, ht] using ih

/-- Sampling a full independent tape and evaluating the fixed loop gives the
same distribution as bounded rejection with early acceptance. -/
theorem sampler_eq (h trials : ℕ) : (draw h trials).map (run h) = fromBits h trials :=
  from_pending h trials (fun _ => false)

/-- Per trial, charge one operation to read each fair bit, five gates per
comparison bit, three gates for the flags and four gates per selected bit. -/
def selectionCost (h trials : ℕ) : ℕ := trials * (10 * width h + 3)

/-- Execute the chronological tape loop with a counter, leaving the separate
factoradic rank decoder outside the selection tally. -/
def scanMetered {h : ℕ} (saved : Bool × Trial h) : List (Trial h) → (Bool × Trial h) × ℕ
  | [] => (saved, 0)
  | t :: rest =>
    let first := advanceMetered saved t
    let tail := scanMetered first.1 rest
    (tail.1, first.2 + tail.2)

theorem scanMetered_correct {h : ℕ} (saved : Bool × Trial h) (tapes : List (Trial h)) :
    scanMetered saved tapes = (tapes.foldl advance saved, selectionCost h tapes.length) := by
  induction tapes generalizing saved with
  | nil => simp [scanMetered, selectionCost]
  | cons t rest ih =>
    simp only [scanMetered, ih, List.foldl_cons, List.length_cons, advance, advanceMetered,
      compare_gates, selectionCost, Nat.succ_mul]
    congr 1
    omega

theorem draw_length (h trials : ℕ) {tapes : List (Trial h)} (ht : tapes ∈ (draw h trials).support) :
    tapes.length = trials := by
  induction trials generalizing tapes with
  | zero => simpa [draw] using ht
  | succ trials ih =>
    simp only [draw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ht
    obtain ⟨t, _, rest, hrest, rfl⟩ := ht
    simp [ih hrest]

theorem selectionCost_le (h trials : ℕ) : selectionCost h trials ≤ 13*trials*(h+1)^2 := by
  have hw : width h ≤ h^2 := by simpa only [one_mul] using bits_bound h 1
  have hp : h^2 ≤ (h+1)^2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hpos : 1 ≤ (h+1)^2 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ trials * (10 * (h+1)^2 + 3) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ trials * (10 * (h+1)^2 + 3 * (h+1)^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end OwfCommit.PermutationTapeMachine
