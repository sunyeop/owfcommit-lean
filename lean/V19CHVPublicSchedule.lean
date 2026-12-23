import V19CHVPublicHistoryTrace

/-! The backward acceptance effect of the CHV schedule on the sender's
fixed public-history oracle space. -/
namespace OwfCommit.V19CHVPublicSchedule

open Matrix ClassicalInteraction V19HeavyParentInstrument V19CHVGlobalPadding
open V19CHVHistoryRouter V19CHVPublicResponse V19CHVAbsorbingHistory
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

attribute [local instance] nodeFintype
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19CHVIdealStrategy.weight OwfCommit.V19CHVIdealStrategy.count
  OwfCommit.V19CHVIdealStrategy.stepKraus from V19CHVIdealStrategy
open private OwfCommit.V19CHVPaddedRead.coords OwfCommit.V19CHVPaddedRead.represent
  OwfCommit.V19CHVPaddedRead.represent_mul from V19CHVPaddedRead

abbrev Plan (n : ℕ) := Option (Fin n)

namespace Plan

/-- The distinguished choice 0 never switches. Choice j+1 switches at j. -/
def fromChoice {n : ℕ} (s : Fin (n+1)) : Plan n :=
  Fin.cases none some s

end Plan

def advance {w : ℕ} (p : ℕ) (H : Transcript) (y : Bits (w+1)) (h : Bits w) : Transcript :=
  H ++ [([V19CHVIdealStrategy.want y h], InteractiveHashing.encodeRow (p + H.length) h)]

@[simp] theorem advance_length {w : ℕ} (p : ℕ) (H : Transcript) (y : Bits (w+1)) (h : Bits w) :
    (advance p H y h).length = H.length + 1 := by simp [advance]

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
  {r k p : ℕ} {q : Q}

local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q
abbrev BankOperator := Matrix G G ℂ

local notation "M" => BankOperator P (r := r) (k := k) (p := p) (q := q)
local notation "axes" => OwfCommit.V19CHVPaddedRead.coords P (r := r) (k := k) (p := p) (q := q)
local notation "repr" => OwfCommit.V19CHVPaddedRead.represent P (r := r) (k := k) (p := p) (q := q)
local notation "recK" => V19CHVPublicFineRead.recordKraus P (r := r) (k := k) (p := p) (q := q)

variable (η : ℝ)

/-- The actual accepted-bit projector for the sampled row and noise coin,
with the CHV normalizer acting on the whole bank before the row gate. -/
def rewindKraus {w : ℕ} (H : Transcript) (y : Bits (w+1)) (h : Bits w) (coin : Bool) : M :=
  Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η coin / OwfCommit.V19CHVIdealStrategy.count w) •
    (read P H (xor (V19CHVIdealStrategy.want y h) coin) *
      publicGate P H (InteractiveHashing.encodeRow (p + H.length) h) *
      (CFC.sqrt (gram P H (p + H.length) η y))⁻¹)

local notation "rewK" => rewindKraus P (r := r) (k := k) (p := p) (q := q) η

section Matrices

variable {A : Type} [Fintype A]

def pullback (K E : Matrix A A ℂ) : Matrix A A ℂ := Kᴴ * E * K

theorem pullback_trace (K E ρ : Matrix A A ℂ) :
    (pullback K E * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
  simpa only [pullback, Matrix.mul_assoc] using (Matrix.trace_mul_cycle (E * K) ρ Kᴴ).symm

end Matrices

/-- Pull back the continuation across each live noise-coin branch.
Coin true aborts and contributes zero to acceptance. -/
def rewindEffect {w : ℕ} (H : Transcript) (y : Bits (w+1)) (E : Bits w → M) : M :=
  ∑ h, pullback (rewK H y h false) (E h)

local notation "rewE" => rewindEffect P (r := r) (k := k) (p := p) (q := q) η

theorem rewindEffect_trace {w : ℕ} (H : Transcript) (y : Bits (w+1)) (E : Bits w → M) (ρ : M) :
    (rewE H y E * ρ).trace =
      ∑ h, (E h * (rewK H y h false * ρ * (rewK H y h false)ᴴ)).trace := by
  simp only [rewindEffect, Matrix.sum_mul, Matrix.trace_sum, pullback_trace]

variable (hp : 0 < η) (hu : η ≤ 1/2)

/-- Record chooses the replacement target. Keep the same bank through
Record and Rewind. Record's residual abort contributes zero. -/
def switchEffect {w : ℕ} (H : Transcript) (E : Bits (w+1) → Bits w → M) : M :=
  ∑ z, pullback (recK H η hp hu (some z)) (rewE H z (E z))

local notation "switchE" => switchEffect P (r := r) (k := k) (p := p) (q := q) η hp hu

theorem switchEffect_trace {w : ℕ} (H : Transcript) (E : Bits (w+1) → Bits w → M) (ρ : M) :
    (switchE H E * ρ).trace =
      ∑ z, ∑ h, let σ := recK H η hp hu (some z) * ρ * (recK H η hp hu (some z))ᴴ
        (E z h * (rewK H z h false * σ * (rewK H z h false)ᴴ)).trace := by
  simp only [switchEffect, Matrix.sum_mul, Matrix.trace_sum, pullback_trace, rewindEffect_trace]

section IdealRewind

local notation "pubRows" => V19CHVPublicInstrument.publicRows P (r := r) (k := k) (p := p) (q := q)

include hp hu in
private theorem inverseRoot_indexed {w : ℕ} (H : Transcript) (y : Bits (w+1)) :
    repr (CFC.sqrt (gram P H (p + H.length) η y))⁻¹ =
      (CFC.sqrt (V19CHVIdealStrategy.coinGram (pubRows H) η y))⁻¹ := by
  let A : M := gram P H (p + H.length) η y
  let B := V19CHVIdealStrategy.coinGram (pubRows H) η y
  let J := (1 : M).submatrix (Equiv.refl G) axes
  have same : B = repr A := V19CHVPublicInstrument.gram_exact P H (p + H.length) η y
  have transport : A * J = J * B := by
    rw [same]
    change A.submatrix (Equiv.refl G) (Equiv.refl G) * J = J * A.submatrix axes axes
    dsimp only [J]
    rw [Matrix.submatrix_mul_equiv _ _ (Equiv.refl G) (Equiv.refl G) axes,
      Matrix.submatrix_mul_equiv _ _ (Equiv.refl G) axes axes, Matrix.mul_one, Matrix.one_mul]
  have relation := V19CHVBlockwise.inverseSqrt_intertwine
    (V19CHVPublicResponse.gram_pos P H (p + H.length) η hp hu y)
    (V19CHVIdealStrategy.coinGram_posDef (pubRows H) η hp hu y) transport
  have restricted := congrArg (fun C => C.submatrix axes id) relation
  have first : J.submatrix axes id = 1 := Matrix.submatrix_one_equiv axes
  rw [← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl G) id,
    ← Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl _) id] at restricted
  change ((CFC.sqrt A)⁻¹).submatrix axes id * J = J.submatrix axes id * (CFC.sqrt B)⁻¹ at restricted
  rw [first, Matrix.one_mul] at restricted
  have left : ((CFC.sqrt A)⁻¹).submatrix axes id * J = repr (CFC.sqrt A)⁻¹ := by
    change ((CFC.sqrt A)⁻¹).submatrix axes (Equiv.refl G) *
      (1 : M).submatrix (Equiv.refl G) axes = _
    rw [Matrix.submatrix_mul_equiv _ _ axes (Equiv.refl G) axes, Matrix.mul_one]
    rfl
  exact left.symm.trans restricted

include hp hu in
/-- In the finite axes of the public Program, a compatible Rewind path
has exactly this bank Kraus matrix. -/
theorem rewindKraus_indexed {w : ℕ} (H : Transcript) (y : Bits (w+1)) (h : Bits w) (coin : Bool) :
    let b := xor (V19CHVIdealStrategy.want y h) coin
    repr (rewK H y h coin) =
      (V19CHVIdealStrategy.rewindInstrument (pubRows H) η hp hu y).kraus
        ⟨h,coin,b⟩ (0:Fin 1) := by
  intro b
  let U : M := read P H b * publicGate P H (InteractiveHashing.encodeRow (p + H.length) h)
  let scale := Real.sqrt (OwfCommit.V19CHVIdealStrategy.weight η coin / OwfCommit.V19CHVIdealStrategy.count w)
  let Root : M := (CFC.sqrt (gram P H (p + H.length) η y))⁻¹
  change repr (scale • (U * Root)) =
    OwfCommit.V19CHVIdealStrategy.stepKraus (pubRows H) η y ⟨h,coin,b⟩ (0:Fin 1) *
      (CFC.sqrt (V19CHVIdealStrategy.coinGram (pubRows H) η y))⁻¹
  have step : OwfCommit.V19CHVIdealStrategy.stepKraus (pubRows H) η y
      ⟨h,coin,b⟩ (0:Fin 1) = scale • repr U := by
    unfold OwfCommit.V19CHVIdealStrategy.stepKraus
    change (if b = b then scale • repr U else 0) = scale • repr U
    rw [ite_eq_left rfl]
  rw [step, Matrix.smul_mul]
  change scale • repr (U * Root) = _
  rw [OwfCommit.V19CHVPaddedRead.represent_mul, show repr Root = _ from inverseRoot_indexed P η hp hu H y]

end IdealRewind

variable (T : Transcript → BankOperator P (r := r) (k := k) (p := p) (q := q))

/-- Run a fixed public plan by backward recursion from the terminal test.
In a switching round the suffix target is taken from the Record label. -/
def effect (noise : ℝ) (positive : 0 < noise) (upper : noise ≤ 1/2) (terminal : Transcript → M)
    (n : ℕ) : Plan n → Transcript → Bits (k+n) → M :=
  Nat.rec
    (motive := fun remaining => Plan remaining → Transcript → Bits (k+remaining) → M)
    (fun _ H _ => terminal H)
    (fun remaining next plan H y =>
      match plan with
      | none => rewindEffect P noise H y fun h =>
          next none (advance p H y h) (Fin.tail y)
      | some i => Fin.cases
          (switchEffect P noise positive upper (w := k+remaining) H fun z h =>
            next none (advance p H z h) (Fin.tail z))
          (fun j => rewindEffect P noise H y fun h =>
            next (some j) (advance p H y h) (Fin.tail y)) i)
    n

@[simp] theorem effect_zero (plan : Plan 0) (H : Transcript) (y : Bits (k+0)) :
    V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T 0 plan H y = T H := rfl

@[simp] theorem effect_normal (n : ℕ) (H : Transcript) (y : Bits (k+(n+1))) :
    V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T (n+1) none H y = rewE H y fun h => V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T n none (advance p H y h) (Fin.tail y) := rfl

@[simp] theorem effect_switch_now (n : ℕ) (H : Transcript) (y : Bits (k+(n+1))) :
    V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T (n+1) (some 0) H y =
      switchE H fun z h => V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T n none (advance p H z h) (Fin.tail z) := rfl

@[simp] theorem effect_switch_later (n : ℕ) (j : Fin n) (H : Transcript) (y : Bits (k+(n+1))) :
    V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T (n+1) (some j.succ) H y =
      rewE H y fun h => V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T n (some j) (advance p H y h) (Fin.tail y) := rfl

/-- The forward path sum of the accepted schedule, from any input bank
operator. The state on each path is carried without renormalization. -/
def pathScore (noise : ℝ) (positive : 0 < noise) (upper : noise ≤ 1/2) (terminal : Transcript → M)
    (n : ℕ) : Plan n → Transcript → Bits (k+n) → M → ℂ :=
  Nat.rec
    (motive := fun remaining => Plan remaining → Transcript → Bits (k+remaining) → M → ℂ)
    (fun _ H _ ρ => (terminal H * ρ).trace)
    (fun remaining next plan H y ρ =>
      match plan with
      | none => ∑ h, let K : M := rewindKraus P noise H y h false
          next none (advance p H y h) (Fin.tail y) (K * ρ * Kᴴ)
      | some i => Fin.cases
          (∑ z : Bits (k+(remaining+1)), ∑ h,
            let R : M := recK H noise positive upper (some z)
            let K : M := rewindKraus P noise H z h false
            next none (advance p H z h) (Fin.tail z) (K * (R * ρ * Rᴴ) * Kᴴ))
          (fun j => ∑ h, let K : M := rewindKraus P noise H y h false
            next (some j) (advance p H y h) (Fin.tail y) (K * ρ * Kᴴ)) i)
    n

theorem effect_trace (n : ℕ) (plan : Plan n) (H : Transcript) (y : Bits (k+n)) (ρ : M) :
    (V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T n plan H y * ρ).trace = pathScore P (r := r) (k := k) (p := p) (q := q) η hp hu T n plan H y ρ := by
  induction n generalizing H ρ with
  | zero => rfl
  | succ n ih =>
    cases plan with
    | none => simp only [effect_normal,rewindEffect_trace,pathScore,ih]
    | some i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [effect_switch_now,switchEffect_trace,pathScore,Fin.cases_zero,ih]
        rfl
      · simp only [effect_switch_later,rewindEffect_trace,pathScore,Fin.cases_succ,ih]

/-- Independently choose a plan, with the same uniform weight on the
never-switch plan and on each possible switching position. -/
def chooseEffect (noise : ℝ) (positive : 0 < noise) (upper : noise ≤ 1/2) (terminal : Transcript → M)
    (n : ℕ) (H : Transcript) (y : Bits (k+n)) : M :=
  ((n+1 : ℝ)⁻¹) • ∑ s : Fin (n+1),
    V19CHVPublicSchedule.effect P noise positive upper terminal n (Plan.fromChoice s) H y

theorem chooseEffect_trace (n : ℕ) (H : Transcript) (y : Bits (k+n)) (ρ : M) :
    (chooseEffect P η hp hu T n H y * ρ).trace =
      ((n+1 : ℝ)⁻¹) • ∑ s : Fin (n+1), pathScore P (r := r) (k := k) (p := p) (q := q) η hp hu T n (Plan.fromChoice s) H y ρ := by
  simp only [chooseEffect,Matrix.smul_mul,Matrix.sum_mul,Matrix.trace_smul,Matrix.trace_sum,effect_trace]

section PastTags

open V19CHVPublicHistoryTrace
local notation "tag" => tagged P (r := r) (k := k) (p := p) (q := q)

theorem rewind_preserves_past {w : ℕ} (H : Transcript) (y : Bits (w+1)) (h : Bits w) (coin : Bool)
    (a : Fin r) (word : W a) (past : a.val < H.length) :
    Sectorwise (tag a word) (rewK H y h coin) :=
  (rewind_sectorwise P H (p + H.length) η y h _ a word past).smul _

include hp hu in
theorem record_preserves_past {w : ℕ} (H : Transcript) (label : Option (Bits (w+1)))
    (a : Fin r) (word : W a) (past : a.val < H.length) :
    Sectorwise (tag a word) (recK H η hp hu label) := by
  intro i j different
  have distinct : (tag a word ∘ axes) ((axes).symm i) ≠ (tag a word ∘ axes) ((axes).symm j) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using different
  exact publicRecord_sectorwise P H a word past η hp hu label (0:Fin 1) ((axes).symm i) ((axes).symm j) distinct

theorem rewindEffect_preserves_past {w : ℕ} (H : Transcript) (y : Bits (w+1)) (E : Bits w → M)
    (a : Fin r) (word : W a) (past : a.val < H.length) (keep : ∀ h, Sectorwise (tag a word) (E h)) :
    Sectorwise (tag a word) (rewE H y E) := by
  apply Sectorwise.sum Finset.univ
  intro h _
  have K := rewind_preserves_past P η H y h false a word past
  exact (K.adjoint.mul (keep h)).mul K

include hp hu in
theorem switchEffect_preserves_past {w : ℕ} (H : Transcript) (E : Bits (w+1) → Bits w → M)
    (a : Fin r) (word : W a) (past : a.val < H.length) (keep : ∀ z h, Sectorwise (tag a word) (E z h)) :
    Sectorwise (tag a word) (switchE H E) := by
  apply Sectorwise.sum Finset.univ
  intro z _
  have R := record_preserves_past P η hp hu H (some z) a word past
  exact (R.adjoint.mul (rewindEffect_preserves_past P η H z (E z) a word past (keep z))).mul R

/-- Every completed bank slot may be treated as classical for the whole
continuation, provided the terminal test also preserves its tag. -/
theorem effect_preserves_past
    (terminal : ∀ H (a : Fin r) (word : W a), a.val < H.length → Sectorwise (tag a word) (T H))
    (n : ℕ) (plan : Plan n) (H : Transcript) (y : Bits (k+n))
    (a : Fin r) (word : W a) (past : a.val < H.length) :
    Sectorwise (tag a word) (V19CHVPublicSchedule.effect P (r := r) (k := k) (p := p) (q := q) η hp hu T n plan H y) := by
  induction n generalizing H with
  | zero => rw [effect_zero]; exact terminal H a word past
  | succ n ih =>
    have before {w : ℕ} (z : Bits (w+1)) (h : Bits w) : a.val < (advance p H z h).length := by
      rw [advance_length]
      omega
    cases plan with
    | none =>
      rw [effect_normal]
      exact rewindEffect_preserves_past P η H y _ a word past
        (fun h => ih none _ _ (before y h))
    | some i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [effect_switch_now]
        exact switchEffect_preserves_past P η hp hu H _ a word past
          (fun z h => ih none _ _ (before z h))
      · rw [effect_switch_later]
        exact rewindEffect_preserves_past P η H y _ a word past
          (fun h => ih (some j) _ _ (before y h))

theorem chooseEffect_preserves_past
    (terminal : ∀ H (a : Fin r) (word : W a), a.val < H.length → Sectorwise (tag a word) (T H))
    (n : ℕ) (H : Transcript) (y : Bits (k+n)) (a : Fin r) (word : W a) (past : a.val < H.length) :
    Sectorwise (tag a word) (chooseEffect P η hp hu T n H y) := by
  unfold chooseEffect
  apply Sectorwise.smul
  exact Sectorwise.sum Finset.univ fun s _ =>
    effect_preserves_past P η hp hu T terminal n (Plan.fromChoice s) H y a word past

/-- At the next stage the just-completed slot is already a past tag.
Thus a fine read of that slot can be collapsed inside the continuation
trace. The input operator can include the unnormalized Record update. -/
theorem effect_refined_next_trace
    (terminal : ∀ H (a : Fin r) (word : W a), a.val < H.length → Sectorwise (tag a word) (T H))
    (n : ℕ) (plan : Plan n) (H : Transcript) (y : Bits (k+n+1)) (h : Bits (k+n))
    (a : Fin r) (atDepth : a.val = H.length) (ρ : M) :
    let E := V19CHVPublicSchedule.effect P η hp hu T n plan (advance p H y h) (Fin.tail y)
    (∑ word : W a,
      let K := V19CHVPublicFineRead.refined P H (p + H.length) a word η y h false
      (E * (K * ρ * Kᴴ)).trace) =
      (E * (rewK H y h false * ρ * (rewK H y h false)ᴴ)).trace := by
  intro E
  apply public_refined_trace P H (p + H.length) a η y h false E ρ
  intro word
  apply effect_preserves_past P η hp hu T terminal n plan (advance p H y h) (Fin.tail y) a word
  rw [advance_length,atDepth]
  exact Nat.lt_succ_self _

end PastTags
end
end OwfCommit.V19CHVPublicSchedule
