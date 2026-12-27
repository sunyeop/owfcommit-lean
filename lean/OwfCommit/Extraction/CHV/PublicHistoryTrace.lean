import OwfCommit.Extraction.CHV.PublicFineRead
import OwfCommit.Extraction.CHV.PublicInstrument
import OwfCommit.Extraction.CHV.AbsorbingHistory
import OwfCommit.Extraction.CHV.HistoryTrace

/-!
# Virtual measurement of a completed CHV bank tag

The public-history oracle may use completed private tags as coherent
controls. It cannot change them. This remains true for its full-register
Gram calculus, and a terminal test resolving the same sectors cannot
observe whether the completed tag was measured.
-/

namespace OwfCommit.CHVPublicHistoryTrace

open Matrix ClassicalInteraction HeavyParentInstrument CHVGlobalPadding
open CHVHistoryRouter CHVPublicResponse CHVPublicFineRead
open CHVAbsorbingHistory
open scoped Classical ComplexOrder MatrixOrder Kronecker

noncomputable section

set_option quotPrecheck false

section Routed

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
    {r k p : ℕ} {q : Q}

local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q

def tagged (a : Fin r) (word : W a) (x : G) : Bool := decide (x.2 a = word)

theorem tag_projector (a : Fin r) (word : W a) :
    projector (tagged P a word) = tagRead P a word := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    by_cases e : i.2 a = word <;> simp [projector, tagged, tagRead, e]
  · simp [projector, tagRead, Matrix.diagonal, h]

private theorem moved {a : Fin r} {word : W a} {x y : G}
    (h : tagged P a word x ≠ tagged P a word y) : x.2 a ≠ y.2 a :=
  fun e => h (by simp [tagged, e])

/-- The active depth is the public history length. Every earlier tag
belongs to the unchanged spectator part of this routed gate. -/
theorem publicGate_before (history : Transcript) (row : Message) (a : Fin r)
    (past : a.val < history.length) {x y : G} (h : x.2 a ≠ y.2 a) :
    publicGate P history row x y = 0 := by
  unfold publicGate
  split
  · rename_i room
    let b : Fin r := ⟨history.length,room⟩
    have different : a ≠ b := fun same => (Nat.ne_of_lt past) (congrArg Fin.val same)
    exact CHVRoutedGate.inactive W b (activePublic P history row b) a different h
  · exact Matrix.one_apply_ne (fun same => h (congrArg (fun z : G => z.2 a) same))

theorem publicGate_sectorwise (history : Transcript) (row : Message) (a : Fin r) (word : W a)
    (past : a.val < history.length) :
    Sectorwise (tagged P a word) (publicGate P history row) :=
  fun _ _ h => publicGate_before P history row a past (moved P h)

theorem publicGate_commutes_tag (history : Transcript) (row : Message) (a : Fin r) (word : W a)
    (past : a.val < history.length) :
    Commute (publicGate P history row) (tagRead P a word) := by
  rw [← tag_projector]
  exact (sectorwise_iff_commute _ _).mp (publicGate_sectorwise P history row a word past)

/-- The literal native gate and its adjoint preserve every inactive
depth even when the chosen workspace is controlled by private history. -/
theorem nativeGate_sectorwise (n : Node P r k p q) (h : Bits (location P r k p q n).width) (a : Fin r)
    (word : W a) (different : a ≠ depth P n) :
    Sectorwise (tagged P a word) (nativeGate P r k p q n h) :=
  fun _ _ changeTag => nativeGate_future P r k p q n h a different (moved P changeTag)

theorem nativeGate_adjoint_sectorwise (n : Node P r k p q) (h : Bits (location P r k p q n).width)
    (a : Fin r) (word : W a) (different : a ≠ depth P n) :
    Sectorwise (tagged P a word) (nativeGate P r k p q n h)ᴴ :=
  (nativeGate_sectorwise P n h a word different).adjoint

private theorem diagonal_sectorwise (v : G → ℂ) (a : Fin r) (word : W a) :
    Sectorwise (tagged P a word) (diagonal v) :=
  fun _ _ h => Matrix.diagonal_apply_ne v (fun e => h (congrArg (tagged P a word) e))

theorem binaryRead_sectorwise (history : Transcript) (b : Bool) (a : Fin r) (word : W a) :
    Sectorwise (tagged P a word) (read P history b) :=
  diagonal_sectorwise P _ a word

theorem effect_sectorwise (history : Transcript) (row : Message) (b : Bool)
    (a : Fin r) (word : W a) (past : a.val < history.length) :
    Sectorwise (tagged P a word) (effect P history row b) := by
  have hU := publicGate_sectorwise P history row a word past
  exact (hU.adjoint.mul (binaryRead_sectorwise P history b a word)).mul hU

theorem gram_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1))
    (a : Fin r) (word : W a) (past : a.val < history.length) :
    Sectorwise (tagged P a word) (gram P history pos η y) :=
  (Sectorwise.one.smul _).add ((Sectorwise.sum Finset.univ
    (fun h _ => effect_sectorwise P history (InteractiveHashing.encodeRow pos h)
      (CHVIdealStrategy.want y h) a word past)).smul _ |>.smul _)

/-- The continuous functional calculus is taken on the complete
register, with all earlier tag sectors intact. -/
theorem gram_spectrum_commutes {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1))
    (a : Fin r) (word : W a) (past : a.val < history.length) (f : ℝ → ℝ) :
    Commute (cfc f (gram P history pos η y)) (tagRead P a word) := by
  rw [← tag_projector]
  exact ((sectorwise_iff_commute _ _).mp (gram_sectorwise P history pos η y a word past)).cfc_real f

theorem gram_sqrt_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1))
    (a : Fin r) (word : W a) (past : a.val < history.length) :
    Sectorwise (tagged P a word) (CFC.sqrt (gram P history pos η y)) :=
  (gram_sectorwise P history pos η y a word past).sqrt

theorem inverseRoot_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1))
    (a : Fin r) (word : W a) (past : a.val < history.length) :
    Sectorwise (tagged P a word) (CFC.sqrt (gram P history pos η y))⁻¹ :=
  (gram_sqrt_sectorwise P history pos η y a word past).inv

/-- The public binary branch, prior to any optional fine read, preserves
every earlier private tag. -/
theorem rewind_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ) (η : ℝ) (y : Bits (w+1))
    (h : Bits w) (b : Bool) (a : Fin r) (word : W a) (past : a.val < history.length) :
    Sectorwise (tagged P a word)
      (read P history b * publicGate P history (InteractiveHashing.encodeRow pos h) *
        (CFC.sqrt (gram P history pos η y))⁻¹) :=
  ((binaryRead_sectorwise P history b a word).mul
    (publicGate_sectorwise P history (InteractiveHashing.encodeRow pos h) a word past)).mul
    (inverseRoot_sectorwise P history pos η y a word past)

theorem refined_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ)
    (active : Fin r) (report : W active) (η : ℝ) (y : Bits (w+1)) (h : Bits w) (coin : Bool)
    (a : Fin r) (word : W a) (past : a.val < history.length) :
    Sectorwise (tagged P a word) (refined P history pos active report η y h coin) := by
  unfold refined
  apply Sectorwise.smul
  exact (((diagonal_sectorwise P _ a word).mul (binaryRead_sectorwise P history _ a word)).mul
    (publicGate_sectorwise P history _ a word past)).mul
    (inverseRoot_sectorwise P history pos η y a word past)

open private OwfCommit.CHVPaddedRead.coords OwfCommit.CHVPaddedRead.represent
  from OwfCommit.Extraction.CHV.PaddedRead

local notation "axes" => OwfCommit.CHVPaddedRead.coords P (r := r) (k := k) (p := p) (q := q)
local notation "indexedTag" => fun a word => tagged P a word ∘ axes
local notation "publicRows" => CHVPublicInstrument.rows P (r := r) (k := k) (p := p) (q := q)

private theorem reindex_sectorwise {K : Matrix G G ℂ} (a : Fin r) (word : W a)
    (stable : Sectorwise (tagged P a word) K) :
    Sectorwise (indexedTag a word)
      (OwfCommit.CHVPaddedRead.represent P (r := r) (k := k) (p := p) (q := q) K) :=
  fun i j h => stable (axes i) (axes j) h

theorem publicRows_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ)
    (a : Fin r) (word : W a) (past : a.val < history.length) :
    ∀ (h : Bits w) b i, Sectorwise (indexedTag a word) ((publicRows history pos h).instrument.kraus b i) :=
  fun h b _ => reindex_sectorwise P a word
    ((binaryRead_sectorwise P history b a word).mul
      (publicGate_sectorwise P history (InteractiveHashing.encodeRow pos h) a word past))

/-- Both actual public Record outcomes preserve the completed tag,
including the residual abort square root on the full padded register. -/
theorem publicRecord_sectorwise {w : ℕ} (history : Transcript)
    (a : Fin r) (word : W a) (past : a.val < history.length)
    (η : ℝ) (positive : 0 < η) (upper : η ≤ 1/2) :
    ∀ (label : Option (Bits (w+1))) i,
      Sectorwise (indexedTag a word)
        ((CHVPublicInstrument.record P history η positive upper).instrument.kraus label i) :=
  record_program_sectorwise (publicRows history (p + history.length))
    (publicRows_sectorwise P history (p + history.length) a word past) η positive upper

theorem publicRewind_sectorwise {w : ℕ} (history : Transcript) (pos : ℕ)
    (a : Fin r) (word : W a) (past : a.val < history.length)
    (η : ℝ) (positive : 0 < η) (upper : η ≤ 1/2) (y : Bits (w+1)) :
    ∀ label i, Sectorwise (indexedTag a word)
      ((CHVIdealStrategy.rewind (publicRows history pos) η positive upper y).instrument.kraus label i) :=
  rewind_program_sectorwise (publicRows history pos)
    (publicRows_sectorwise P history pos a word past) η positive upper y

end Routed

section Measurement

variable {A V : Type} [Fintype A] [Fintype V] (tag : A → V)

/-- Computational-basis measurement of a tag with the outcome discarded.
The quantum state need not be diagonal, positive, or normalized. -/
def measureTag (ρ : Matrix A A ℂ) : Matrix A A ℂ :=
  ∑ v, projector (fun i => decide (tag i = v)) * ρ * projector (fun i => decide (tag i = v))

theorem measureTag_entry (ρ : Matrix A A ℂ) (i j : A) :
    measureTag tag ρ i j = if tag i = tag j then ρ i j else 0 := by
  simp only [measureTag, Matrix.sum_apply, projector, Matrix.mul_diagonal, Matrix.diagonal_mul,
    decide_eq_true_eq]
  by_cases h : tag i = tag j
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single_of_mem (tag i) (Finset.mem_univ _)]
    · simp [h]
    · intro v _ hv
      simp [Ne.symm hv]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro v _
    by_cases e : tag i = v
    · simp [e, show tag j ≠ v by exact fun ej => h (e.trans ej.symm)]
    · simp [e]

/-- Each sector test commutes with the complete measurement if and only
if it does not couple distinct values of the measured tag. -/
theorem terminal_trace_measureTag (E ρ : Matrix A A ℂ)
    (stable : ∀ v, Sectorwise (fun i => decide (tag i = v)) E) :
    (E * measureTag tag ρ).trace = (E * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases same : tag j = tag i
  · rw [measureTag_entry, ite_eq_left same]
  · have zero := stable (tag i) i j (by simp [same])
    simp [zero]

theorem terminal_trace_virtual (E ρ : Matrix A A ℂ)
    (stable : ∀ v, Commute E (projector (fun i => decide (tag i = v)))) :
    (E * measureTag tag ρ).trace = (E * ρ).trace :=
  terminal_trace_measureTag tag E ρ (fun v => (sectorwise_iff_commute _ _).mpr (stable v))

/-- A complete future Kraus path, followed by a terminal effect on that
path. Earlier tag measurement can be inserted at the input boundary. -/
theorem path_trace_virtual (K E ρ : Matrix A A ℂ)
    (gate : ∀ v, Sectorwise (fun i => decide (tag i = v)) K)
    (keep : ∀ v, Sectorwise (fun i => decide (tag i = v)) E) :
    (E * (K * measureTag tag ρ * Kᴴ)).trace = (E * (K * ρ * Kᴴ)).trace := by
  calc
    _ = ((Kᴴ * E * K) * measureTag tag ρ).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (E * K) (measureTag tag ρ) Kᴴ
    _ = ((Kᴴ * E * K) * ρ).trace :=
      terminal_trace_measureTag tag _ ρ (fun v => ((gate v).adjoint.mul (keep v)).mul (gate v))
    _ = _ := by simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_cycle (E * K) ρ Kᴴ).symm

/-- The result is termwise in the fine Kraus paths of a later experiment,
so it also holds after summing its adaptive terminal outcomes. -/
theorem path_sum_trace_virtual {J : Type} [Fintype J] (K E : J → Matrix A A ℂ) (ρ : Matrix A A ℂ)
    (gate : ∀ j v, Sectorwise (fun i => decide (tag i = v)) (K j))
    (keep : ∀ j v, Sectorwise (fun i => decide (tag i = v)) (E j)) :
    (∑ j, (E j * (K j * measureTag tag ρ * (K j)ᴴ)).trace) =
      ∑ j, (E j * (K j * ρ * (K j)ᴴ)).trace :=
  Finset.sum_congr rfl fun j _ => path_trace_virtual tag (K j) (E j) ρ (gate j) (keep j)

omit [Fintype A] [Fintype V] in
theorem sectorwise_reference {R : Type} [DecidableEq R] (K : Matrix A A ℂ) (v : V)
    (stable : Sectorwise (fun i => decide (tag i = v)) K) :
    Sectorwise (fun p : A × R => decide (tag p.1 = v)) (K ⊗ₖ (1 : Matrix R R ℂ)) := by
  intro i j h
  simp [stable i.1 j.1 h]

theorem path_trace_virtual_reference {R : Type} [Fintype R] (K E : Matrix A A ℂ)
    (ρ : Matrix (A × R) (A × R) ℂ)
    (gate : ∀ v, Sectorwise (fun i => decide (tag i = v)) K)
    (keep : ∀ v, Sectorwise (fun i => decide (tag i = v)) E) :
    let K' := K ⊗ₖ (1 : Matrix R R ℂ)
    let E' := E ⊗ₖ (1 : Matrix R R ℂ)
    (E' * (K' * measureTag (tag ∘ Prod.fst) ρ * (K')ᴴ)).trace =
      (E' * (K' * ρ * (K')ᴴ)).trace :=
  path_trace_virtual (tag ∘ Prod.fst) _ _ ρ
    (fun v => sectorwise_reference tag K v (gate v))
    (fun v => sectorwise_reference tag E v (keep v))

/-- Applying the optional fine projectors to the output of an unrefined
branch and then forgetting the result does not change its terminal score. -/
theorem refine_output_trace (K E ρ : Matrix A A ℂ)
    (keep : ∀ v, Sectorwise (fun i => decide (tag i = v)) E) :
    (∑ v, let M := projector (fun i => decide (tag i = v)) * K
      (E * (M * ρ * Mᴴ)).trace) = (E * (K * ρ * Kᴴ)).trace := by
  rw [← terminal_trace_measureTag tag E (K * ρ * Kᴴ) keep, measureTag, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Matrix.conjTranspose_mul, projector_adjoint, Matrix.mul_assoc]

end Measurement

section BinaryRefinement

variable {d : ℕ} {Q : Type} (P : (pos w : ℕ) → Q → Bits w → Program (Option (Bool × Q)) d)
    {r k p : ℕ} {q : Q}

local notation "W" => Slot P r k p q
local notation "G" => Global P r k p q

open private OwfCommit.CHVIdealStrategy.weight OwfCommit.CHVIdealStrategy.count
  from OwfCommit.Extraction.CHV.IdealStrategy

/-- The actual public binary branch keeps the same score after optionally
reading its fine tag. The input may already be the unnormalized output
of Record, so no measurement is inserted between Record and Rewind. -/
theorem public_refined_trace {w : ℕ} (history : Transcript) (pos : ℕ) (a : Fin r)
    (η : ℝ) (y : Bits (w+1)) (h : Bits w) (coin : Bool) (E ρ : Matrix G G ℂ)
    (keep : ∀ word : W a, Sectorwise (tagged P a word) E) :
    let rate := Real.sqrt (OwfCommit.CHVIdealStrategy.weight η coin /
      OwfCommit.CHVIdealStrategy.count w)
    let K := rate • (read P history (xor (CHVIdealStrategy.want y h) coin) *
      publicGate P history (InteractiveHashing.encodeRow pos h) * (CFC.sqrt (gram P history pos η y))⁻¹)
    (∑ word : W a, let M := refined P history pos a word η y h coin
      (E * (M * ρ * Mᴴ)).trace) = (E * (K * ρ * Kᴴ)).trace := by
  intro rate K
  have tags (word : W a) :
      (fun x : G => @decide (x.2 a = word) (Classical.propDecidable _)) = tagged P a word := by
    funext x
    unfold tagged
    exact congrArg (fun u => @decide (x.2 a = word) u) (Subsingleton.elim _ _)
  have stable (word : W a) :
      Sectorwise (fun x : G => @decide (x.2 a = word) (Classical.propDecidable _)) E :=
    (tags word).symm ▸ keep word
  rw [← refine_output_trace (fun x : G => x.2 a) K E ρ stable]
  apply Finset.sum_congr rfl
  intro word _
  rw [tags word, tag_projector]
  simp only [refined, K, rate, Matrix.mul_smul, Matrix.mul_assoc]

end BinaryRefinement

section Adaptive

open CHVHistoryTrace

variable {A H O J : Type} [Fintype A] [Fintype H] [Fintype O] [Fintype J]

/-- Apply the existing adaptive history trace theorem on both inputs.
The virtual measurement preserves every diagonal history slice. -/
theorem adaptive_terminal_virtual (tree : Continuation A H O J) (ρ : Block (A × H)) :
    traceHistory (globalResult tree (measureTag Prod.snd ρ)) =
      traceHistory (globalResult tree ρ) := by
  rw [adaptive_marginal, adaptive_marginal]
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (localResult h tree)
  ext i j : 1
  simp [sector, measureTag_entry]

end Adaptive
end
end OwfCommit.CHVPublicHistoryTrace
