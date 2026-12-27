import OwfCommit.Extraction.CHV.ExecutionPrefix
import OwfCommit.Extraction.CHV.PublicSchedule

/-! Terminal testing and rejection on a prefix of the public transcript.
The terminal test reads the completed private bank, retaining both the
successful row and every earlier hidden path. -/
namespace OwfCommit.CHVHistoryEffect
open Matrix ClassicalInteraction InteractiveHashing HeavyParentInstrument CHVGlobalPadding
open CHVStoppedHistory CHVPublicSchedule CHVPublicHistoryTrace CHVAbsorbingHistory
open CHVRetainedTag
open scoped Classical
noncomputable section
attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option maxHeartbeats 700000
variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}
local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q
local notation "M" => Matrix (Global P r k p q) (Global P r k p q) ℂ
local notation "B" => Bank (Slot P r k p q)

def terminal (T : PublicTranscript r k × Q → Operator d) (H : Transcript) : M :=
  blockDiagonal fun bank : B => (decode P bank H).elim 0 T

theorem terminal_keeps (T : PublicTranscript r k × Q → Operator d) (H : Transcript)
    (a : Fin r) (v : W a) : Sectorwise (tagged P a v) (terminal P (p := p) (q := q) T H) := by
  intro x y diff
  have ne : x.2 ≠ y.2 := fun eq => diff (by simp [tagged,eq])
  simp [terminal,Matrix.blockDiagonal_apply,ne]

theorem terminal_insert (T : PublicTranscript r k × Q → Operator d) (H : Transcript) (bank : B) :
    (bankInjection P bank)ᴴ * terminal P T H * bankInjection P bank = (decode P bank H).elim 0 T := by
  ext i j : 1
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,bankInjection,terminal,
    Matrix.blockDiagonal_apply,ite_mul,mul_ite,Fintype.sum_prod_type]

def Past (bank : B) (n : ℕ) (x : G) : Prop := ∀ a : Fin r, a.val < n → x.2 a = bank a

def Vanishes (bank : B) (n : ℕ) (A : M) : Prop :=
  ∀ x y : G, Past P bank n x → Past P bank n y → A x y = 0

private theorem below_zero {bank : B} {n : ℕ} {K : M}
    (diagonal : ∀ a : Fin r, a.val < n → ∀ v, Sectorwise (tagged P a v) K)
    (x y : G) (outside : ¬Past P bank n x) (inside : Past P bank n y) : K x y = 0 := by
  classical
  unfold Past at outside
  push Not at outside
  obtain ⟨a,ha,diff⟩ := outside
  apply diagonal a ha (bank a) x y
  simp [tagged,diff,inside a ha]

private theorem pull_vanishes {bank : B} {n : ℕ} {K E : M}
    (keep : ∀ a : Fin r, a.val < n → ∀ v, Sectorwise (tagged P a v) K)
    (null : Vanishes P bank n E) : Vanishes P bank n (pullback K E) := by
  intro x y hx hy
  unfold pullback
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : Past P bank n b
  · rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : Past P bank n a
    · rw [null a b ha hb,mul_zero,zero_mul]
    · rw [Matrix.conjTranspose_apply,below_zero P keep a x ha hx]
      simp
  · rw [below_zero P keep b y hb hy,mul_zero]

private theorem sum_vanishes {ι : Type} [Fintype ι] {bank : B} {n : ℕ} {A : ι → M}
    (null : ∀ i, Vanishes P bank n (A i)) : Vanishes P bank n (∑ i, A i) := by
  intro x y hx hy
  simpa only [Matrix.sum_apply] using Finset.sum_eq_zero (s := Finset.univ) (fun i _ => null i x y hx hy)

variable (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2) (T : PublicTranscript r k × Q → Operator d)

local notation "physical" => CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu (terminal P T)

private theorem rewind_null {w : ℕ} (H : Transcript) (y : Bits (w+1)) (E : Bits w → M)
    (bank : B) (n : ℕ) (old : n ≤ H.length) (null : ∀ h, Vanishes P bank n (E h)) :
    Vanishes P bank n (rewindEffect P η H y E) :=
  sum_vanishes P (fun h => pull_vanishes P
    (fun a ha v => rewind_preserves_past P η H y h false a v (lt_of_lt_of_le ha old)) (null h))

private theorem switch_null {w : ℕ} (H : Transcript) (E : Bits (w+1) → Bits w → M)
    (bank : B) (n : ℕ) (old : n ≤ H.length) (null : ∀ z h, Vanishes P bank n (E z h)) :
    Vanishes P bank n (switchEffect P η hp hu H E) :=
  sum_vanishes P (fun z => pull_vanishes P
    (fun a ha v => record_preserves_past P η hp hu H (some z) a v (lt_of_lt_of_le ha old))
    (rewind_null P η H z (E z) bank n old (null z)))

/-- A failed decoder prefix has zero accepting weight, even if later
registers are coherent or are filled using a switched target. -/
theorem rejects (bank : B) (fixed : ℕ) (n : ℕ) (plan : Plan n) (H : Transcript)
    (y : Bits (k+n)) (old : fixed ≤ H.length)
    (reject : ∀ (later : Transcript) (b : B), (∀ a : Fin r, a.val < fixed → b a = bank a) →
      decode P b (H ++ later) = none) : Vanishes P bank fixed (physical n plan H y) := by
  induction n generalizing H with
  | zero =>
    change Vanishes P bank fixed (terminal P T H)
    intro x y hx _
    have no := reject [] x.2 hx
    rw [List.append_nil] at no
    simp [terminal,Matrix.blockDiagonal_apply,no]
  | succ n ih =>
    have go {w : ℕ} (z : Bits (w+1)) (h : Bits w) (next : Plan n) (target : Bits (k+n)) :
        Vanishes P bank fixed (physical n next (advance p H z h) target) := by
      apply ih next _ _ (by rw [advance_length]; omega)
      intro tail b same
      simpa only [advance,List.append_assoc] using
        reject ([([CHVIdealStrategy.want z h],encodeRow (p+H.length) h)] ++ tail) b same
    cases plan with
    | none => exact rewind_null P η _ _ _ bank fixed old (fun h => go y h none _)
    | some i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact switch_null P η hp hu _ _ bank fixed old (fun z h => go z h none _)
      · exact rewind_null P η _ _ _ bank fixed old (fun h => go y h (some j) _)

theorem compression_zero (bank : B) (n : ℕ) (A : M) (null : Vanishes P bank n A) :
    (bankInjection P bank)ᴴ * A * bankInjection P bank = 0 := by
  ext i j : 1
  have cell : A (i,bank) (j,bank) = 0 := null _ _ (fun _ _ => rfl) (fun _ _ => rfl)
  simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,bankInjection,
    ite_mul,mul_ite,Fintype.sum_prod_type] using cell

end
end OwfCommit.CHVHistoryEffect
