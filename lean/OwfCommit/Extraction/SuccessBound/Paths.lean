import OwfCommit.Extraction.SuccessBound.Norms
import OwfCommit.Trees.SeededTreeHiding

/-! Common public paths for two ordered opening labels. The suffix
indexes both labels by back-substitution, so every row is compatible with
both factorizations, including when the sender retains quantum memory. -/
namespace OwfCommit.ExtractionBoundPaths

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ExtractionBoundIdentity CHVIdealStrategy CHVPublicHonest
open private OwfCommit.SeededTreeHiding.Root.root_compatibility from OwfCommit.Trees.SeededTreeHiding
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {r k d : ℕ}

def extend (h : Bits (k+r)) (b : Bool) (τ : PublicTranscript r k) :
    PublicTranscript (r+1) k := ((h,b),τ)

theorem lookup_extend (h : Bits (k+r)) (b : Bool) (τ : PublicTranscript r k)
    (u : Bits k) (y : Bits (k+(r+1))) :
    lookup (m := r+1) (k := k) (extend (r := r) (k := k) h b τ) u = y ↔ b = want y h ∧ lookup τ u = Fin.tail y :=
  OwfCommit.SeededTreeHiding.Root.root_compatibility y h b τ u

theorem compatible (h : Bits (k+r)) (b : Bool) (τ : PublicTranscript r k) (u : Bits k) :
    b = want (lookup (m := r+1) (k := k) (extend (r := r) (k := k) h b τ) u) h :=
  ((lookup_extend h b τ u _).mp rfl).1

def finish (H : Transcript) (τ : PublicTranscript r k) := H ++ encodeFrom H.length τ

theorem finish_extend (H : Transcript) (h : Bits (k+r)) (b : Bool) (τ : PublicTranscript r k) :
    finish H (extend h b τ) = finish (appendRow 0 H h b) τ := by
  simp only [finish, List.length_append, List.length_singleton, appendRow, extend, encodeFrom, zero_add,
    List.append_assoc, List.singleton_append]

theorem sum_start (f : PublicTranscript 0 k → ℝ) :
    ∑ τ, f τ = f () := by
  change (∑ τ : Unit, f τ) = _
  exact Fintype.sum_unique (fun τ : Unit => f τ)

theorem sum_extend (f : PublicTranscript (r+1) k → ℝ) :
    ∑ τ, f τ = ∑ h, ∑ b, ∑ τ, f (extend h b τ) := by
  change (∑ τ : (Bits (k+r) × Bool) × PublicTranscript r k, f τ) = _
  simp only [Fintype.sum_prod_type, extend]

theorem segment_succ {R : Type*} [Ring R] (A : ℕ → R) (i j : ℕ) :
    ExtractionBoundIdentity.segment A (i+1) (j+1) = ExtractionBoundIdentity.segment (fun t => A (t+1)) i j := by
  induction j with
  | zero => simp [ExtractionBoundIdentity.segment]
  | succ j ih =>
    conv_lhs => rw [ExtractionBoundIdentity.segment]
    conv_rhs => rw [ExtractionBoundIdentity.segment]
    simp only [Nat.succ_le_succ_iff, ih]

theorem segment_initial {R : Type*} [Ring R] (A : ℕ → R) (j : ℕ) :
    ExtractionBoundIdentity.segment A 0 (j+1) = ExtractionBoundIdentity.segment (fun t => A (t+1)) 0 j * A 0 := by
  rw [segment_split A (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le j)),
    segment_succ A 0 j, segment_step A (Nat.le_refl 0), segment_self, mul_one]

theorem segment_eval {R Ω : Type*} [Ring R] (A : ℕ → Ω → R) (i j : ℕ) (ω : Ω) :
    ExtractionBoundIdentity.segment A i j ω = ExtractionBoundIdentity.segment (fun t => A t ω) i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    conv_lhs => rw [ExtractionBoundIdentity.segment]
    conv_rhs => rw [ExtractionBoundIdentity.segment]
    split <;> simp only [Pi.mul_apply, Pi.one_apply, ih]

/-- The row functional may depend on the entire past and the remaining label. -/
def path (F : ∀ {w : ℕ}, Transcript → Bits w → Bool → Bits (w+1) → Operator d)
    (H : Transcript) (τ : PublicTranscript r k) (u : Bits k) : ℕ → Operator d :=
  Nat.rec (motive := fun n => Transcript → PublicTranscript n k → ℕ → Operator d)
    (fun _ _ _ => 1)
    (fun n next G σ i => Nat.casesOn i
      (F G σ.1.1 σ.1.2 (lookup (m := n+1) (k := k) σ u))
      (fun j => next (appendRow 0 G σ.1.1 σ.1.2) σ.2 j)) r H τ

variable (S : Sender d) (η : ℝ) (hp : 0 < η) (hu : η ≤ 1/2)

def scaledRow {w : ℕ} (H : Transcript) (h : Bits w) (b : Bool) : Operator d :=
  Real.sqrt (2 * ((1-η) / (Fintype.card (Bits w) : ℝ))) •
    (S.read H b * S.gate H (encodeRow (0 + H.length) h))

def live {w : ℕ} (H : Transcript) (h : Bits w) (y : Bits (w+1)) : Operator d :=
  S.rewind η hp hu H (0 + H.length) y h false

def mark {w : ℕ} (H : Transcript) (y : Bits (w+1)) : Operator d :=
  Real.sqrt 2 • S.record η hp hu H (0 + H.length) (some y)

def actual (H : Transcript) (τ : PublicTranscript r k) : ℕ → Operator d :=
  path (fun H h b _ => scaledRow S η H h b) H τ (fun _ => false)

def target (H : Transcript) (τ : PublicTranscript r k) (u : Bits k) : ℕ → Operator d :=
  path (fun H h _ y => live S η hp hu H h y) H τ u

def error (H : Transcript) (τ : PublicTranscript r k) (u : Bits k) : ℕ → Operator d :=
  path (fun H _ _ y => mark S η hp hu H y) H τ u

theorem factor (H : Transcript) (τ : PublicTranscript r k) (u : Bits k) (i : ℕ) (hi : i < r) :
    actual S η H τ i = target S η hp hu H τ u i * (1 - error S η hp hu H τ u i) := by
  induction r generalizing H i with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ r ih =>
    change (Bits (k+r) × Bool) × PublicTranscript r k at τ
    obtain ⟨⟨h,b⟩,τ⟩ := τ
    cases i with
    | zero =>
      exact ExtractionBoundNorms.row_factor S hp hu H (0+H.length)
        (lookup (m := r+1) (k := k) (extend (r := r) (k := k) h b τ) u) h b (compatible h b τ u)
    | succ i => exact ih (appendRow 0 H h b) τ i (Nat.lt_of_succ_lt_succ hi)

def honestPath (H : Transcript) (τ : PublicTranscript r k) :=
  ExtractionBoundIdentity.segment (actual S η H τ) 0 r

def normalPath (H : Transcript) (τ : PublicTranscript r k) (v : Bits k) :=
  ExtractionBoundIdentity.segment (target S η hp hu H τ v) 0 r

def singlePath (H : Transcript) (τ : PublicTranscript r k) (u v : Bits k) (j : ℕ) :=
  ExtractionBoundIdentity.segment (target S η hp hu H τ v) j r * error S η hp hu H τ v j *
    ExtractionBoundIdentity.segment (target S η hp hu H τ u) 0 j

def doublePath (H : Transcript) (τ : PublicTranscript r k) (u v : Bits k) (i j : ℕ) :=
  ExtractionBoundIdentity.segment (target S η hp hu H τ v) j r * error S η hp hu H τ v j *
    ExtractionBoundIdentity.segment (target S η hp hu H τ u) i j * error S η hp hu H τ u i *
    ExtractionBoundIdentity.segment (actual S η H τ) 0 i

variable (H : Transcript) (h : Bits (k+r)) (b : Bool) (τ : PublicTranscript r k) (u v : Bits k)

theorem honest_extend :
    honestPath S η H (extend h b τ) =
      honestPath S η (appendRow 0 H h b) τ * scaledRow S η H h b := by
  unfold honestPath
  rw [segment_initial]
  rfl

theorem normal_extend :
    normalPath S η hp hu H (extend h b τ) v =
      normalPath S η hp hu (appendRow 0 H h b) τ v *
        live S η hp hu H h (lookup (m := r+1) (k := k) (extend (r := r) (k := k) h b τ) v) := by
  unfold normalPath
  rw [segment_initial]
  rfl

theorem single_zero {n : ℕ} (σ : PublicTranscript (n+1) k) :
    singlePath S η hp hu H σ u v 0 =
      normalPath S η hp hu H σ v * mark S η hp hu H (lookup (m := n+1) (k := k) σ v) := by
  rw [singlePath, segment_self, mul_one]
  rfl

theorem single_extend (j : ℕ) :
    singlePath S η hp hu H (extend h b τ) u v (j+1) =
      singlePath S η hp hu (appendRow 0 H h b) τ u v j *
        live S η hp hu H h (lookup (m := r+1) (k := k) (extend (r := r) (k := k) h b τ) u) := by
  unfold singlePath
  rw [segment_succ,segment_initial,← mul_assoc]
  rfl

theorem double_zero {n : ℕ} (σ : PublicTranscript (n+1) k) (j : ℕ) :
    doublePath S η hp hu H σ u v 0 j =
      singlePath S η hp hu H σ u v j * mark S η hp hu H (lookup (m := n+1) (k := k) σ u) := by
  rw [doublePath, segment_self, mul_one]
  rfl

theorem double_extend (i j : ℕ) :
    doublePath S η hp hu H (extend h b τ) u v (i+1) (j+1) =
      doublePath S η hp hu (appendRow 0 H h b) τ u v i j * scaledRow S η H h b := by
  unfold doublePath
  rw [segment_succ,segment_succ,segment_initial,← mul_assoc]
  rfl

end
end OwfCommit.ExtractionBoundPaths
