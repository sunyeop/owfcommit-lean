import OwfCommit.Binding.CausalIH

/-! The November 2007 HNORV protocol uses the fixed triangular pivots of
the native receiver. The journal protocol's rank-conditioned rows have
a different law even before the first answer. -/
namespace OwfCommit.TriangularTransfer

open ClassicalInteraction InteractiveHashing NativeIHSource CausalIH
open scoped Classical ENNReal
noncomputable section

private abbrev zeroRow (n : ℕ) : Bits n := fun _ => false

/-- The first row of the journal protocol is uniform among all nonzero
rows. Only this first marginal is needed to distinguish the protocols. -/
def journalFirst (n : ℕ) : PMF (Bits (n+1)) := by
  letI : Nonempty {r : Bits (n+1) // r ≠ zeroRow (n+1)} :=
    ⟨⟨cons true (zeroRow n), fun eq => by
      have bit := congrFun eq 0
      simp [zeroRow] at bit⟩⟩
  exact (PMF.uniformOfFintype {r : Bits (n+1) // r ≠ zeroRow (n+1)}).map Subtype.val

theorem mem_journalFirst {n : ℕ} {row : Bits (n+1)} :
    row ∈ (journalFirst n).support ↔ row ≠ zeroRow (n+1) := by
  unfold journalFirst
  rw [PMF.mem_support_map_iff]
  constructor
  · rintro ⟨⟨r,nz⟩,_,rfl⟩
    exact nz
  · intro nz
    exact ⟨⟨row,nz⟩, by simp, rfl⟩

/-- A fixed relabeling of row coordinates cannot make the first triangular
row uniform outside the zero span. This holds even for arbitrary bijections. -/
theorem first_laws_ne_after_equiv (n : ℕ) (e : Bits (n+2) ≃ Bits (n+2)) :
    ((PMF.uniformOfFintype (Bits (n+1))).map (fun r => e (cons true r))) ≠ journalFirst (n+1) := by
  let a : Bits (n+2) := zeroRow (n+2)
  let b : Bits (n+2) := cons false (cons true (zeroRow n))
  have ab : a ≠ b := by
    intro same
    have bit := congrFun same (Fin.succ 0)
    simp [a,b,zeroRow] at bit
  have outside (r : Bits (n+2)) (first : r 0 = false) (nz : e r ≠ zeroRow (n+2))
      (same : (PMF.uniformOfFintype (Bits (n+1))).map (fun t => e (cons true t)) = journalFirst (n+1)) : False := by
    have mem := mem_journalFirst.mpr nz
    rw [← same, PMF.mem_support_map_iff] at mem
    obtain ⟨t,_,hit⟩ := mem
    have bit := congrFun (e.injective hit) 0
    simp [first] at bit
  intro same
  by_cases nz : e a ≠ zeroRow (n+2)
  · exact outside a rfl nz same
  · have ha : e a = zeroRow (n+2) := not_ne_iff.mp nz
    exact outside b (by simp [b]) (fun hb => ab (e.injective (ha.trans hb.symm))) same

/-- At depth `i` a rank-conditioned row has `2^q - 2^i` choices. Over a
triangular prefix the fixed next pivot accepts exactly `2^(q-i-1)`. -/
def pivotConditioningLoss (q i : ℕ) : ℝ := ((2 : ℝ)^q - 2^i) / 2^(q-i-1)

theorem pow_le_pivotConditioningLoss {q i : ℕ} (hi : i < q) :
    (2 : ℝ)^i ≤ pivotConditioningLoss q i := by
  unfold pivotConditioningLoss
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^(q-i-1))).mpr
  have exponent : i + (q-i-1) = q-1 := by omega
  have q_succ : q = (q-1)+1 := by omega
  have narrow : (2 : ℝ)^i ≤ 2^(q-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have wide : (2 : ℝ)^q = 2^(q-1)*2 := by conv_lhs => rw [q_succ, pow_succ]
  rw [← pow_add, exponent, wide]
  linarith

/-- Conditioning the journal experiment on the triangular pivots cannot
have a width-independent probability loss. -/
theorem tapeConditioningLoss_ge {m q : ℕ} (fits : m ≤ q) :
    (2 : ℝ)^(∑ i ∈ Finset.range m, i) ≤ ∏ i ∈ Finset.range m, pivotConditioningLoss q i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, pow_add]
    exact mul_le_mul (ih (Nat.le_of_succ_le fits)) (pow_le_pivotConditioningLoss fits)
      (by positivity) ((by positivity : (0 : ℝ) ≤ 2^(∑ i ∈ Finset.range m, i)).trans
        (ih (Nat.le_of_succ_le fits)))

/-- The row appearing at the current draft pivot is precisely the zero
prefix, fixed one and uniform suffix of the native row encoding. -/
theorem nativeRow_mem {n position : ℕ} {row : Message} :
    row ∈ ((PMF.uniformOfFintype (Bits n)).map (encodeRow position)).support ↔
      ∃ suffix : Bits n, row = List.replicate position false ++ true :: List.ofFn suffix := by
  rw [PMF.mem_support_map_iff]
  constructor
  · rintro ⟨suffix,_,rfl⟩
    exact ⟨suffix,rfl⟩
  · rintro ⟨suffix,rfl⟩
    exact ⟨suffix,by simp,rfl⟩

theorem nativeRow_probability {n : ℕ} (position : ℕ) (suffix : Bits n) :
    ((PMF.uniformOfFintype (Bits n)).map (encodeRow position)) (encodeRow position suffix) =
      (Fintype.card (Bits n) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single suffix]
  · simp [PMF.uniformOfFintype_apply]
  · intro other different
    have enc_ne : encodeRow position suffix ≠ encodeRow position other := by
      intro same
      have decoded := congrArg (decodeRow n position) same
      simp only [decodeRow_encodeRow, Option.some.injEq] at decoded
      exact different decoded.symm
    simp [enc_ne]

theorem strategy_challenges {m k : ℕ} (a : Strategy m k) (rows : Rows m k) :
    challenges (a.transcript rows) = rows := by
  induction m with
  | zero => cases rows; rfl
  | succ m ih =>
    rcases rows with ⟨row,tail⟩
    change (row, challenges (Strategy.transcript (a row).2 tail)) = (row,tail)
    rw [ih]

/-- The affine output from the equations in the triangular draft, before
choosing a representation for the free coordinates. -/
def draftOutput {m k : ℕ} (a : Strategy m k) (rows : Rows m k) : Finset (Bits (k+m)) :=
  Finset.univ.filter fun y => honestTranscript rows y = a.transcript rows

theorem draftOutput_eq_image {m k : ℕ} (a : Strategy m k) (rows : Rows m k) :
    draftOutput a rows = Finset.univ.image (lookup (a.transcript rows)) := by
  ext y
  simp only [draftOutput, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro agrees
    exact ⟨privateIndex y, agrees ▸ lookup_honest rows y⟩
  · rintro ⟨z,rfl⟩
    simpa only [strategy_challenges a rows] using honest_lookup (a.transcript rows) z

theorem draft_count_eq {m k : ℕ} (a : Strategy m k) (rows : Rows m k) (Γ : Finset (Bits (k+m))) :
    (draftOutput a rows ∩ Γ).card = compatibleCount Γ (a.transcript rows) := by
  rw [draftOutput_eq_image, compatibleCount_eq_card_image]

/-- The two external numerical reports for the November 2007 draft, stated
in terms of its affine common output on the independent suffix tape.
The two-output rate uses the non-strict bound, including the empty set. -/
structure DraftFixedSet (m k : ℕ) (c : ℝ) : Prop where
  mean : ∀ (Γ : Finset (Bits (k+m))) (a : Strategy m k),
    expect (uniformRows k m) (fun rows => ((draftOutput a rows ∩ Γ).card : ℝ≥0∞)) ≤
      ENNReal.ofReal (max 24 ((2 : ℝ)^(k+1) * labelDensity Γ))
  two : ∀ (Γ : Finset (Bits (k+m))) (a : Strategy m k),
    ((uniformRows k m).map (fun rows => decide (2 ≤ (draftOutput a rows ∩ Γ).card))) true ≤
      hnorvTwoRate c Γ

/-- Identifying the common output and its law transfers the draft bounds
to the native deterministic strategy interface with the same parameters. -/
theorem DraftFixedSet.toClassicalFixedSet {m k : ℕ} {c : ℝ} (draft : DraftFixedSet m k c) :
    ClassicalFixedSet m k c := by
  constructor
  · intro Γ a
    have h := draft.mean Γ a
    simp_rw [draft_count_eq] at h
    rw [Strategy.law, expect_map]
    refine h.trans (ENNReal.ofReal_le_ofReal (max_le ?_ ?_))
    · have density : 0 ≤ labelDensity Γ := by unfold labelDensity; positivity
      have term : 0 ≤ (2 : ℝ)^(k+1) * labelDensity Γ := by positivity
      linarith
    · linarith
  · intro Γ a
    have h := draft.two Γ a
    rw [← expect_indicator] at h
    simp_rw [draft_count_eq, decide_eq_true_eq] at h
    rw [Strategy.law, expect_map]
    exact h

end
end OwfCommit.TriangularTransfer
