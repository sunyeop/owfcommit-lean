import OwfCommit.Hashing.TargetReduction.Product
import OwfCommit.Hashing.TargetReduction.Sparse
import OwfCommit.Hashing.NativeTargetHash

/-! An explicit one-bit compression step. The affine input map and linear output map leave only an exponentially small exceptional set at the selected public widths. -/
namespace OwfCommit.TargetReductionCore

open TargetReductionMean TargetReductionLinear TargetReductionBucket TargetReductionGap TargetReductionConcentration TargetReductionThreshold TargetReductionProduct TargetReductionSparse
open NativeTargetHash (pack)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v r n d B T : ℕ}

abbrev Start (v d T : ℕ) := MatrixKey d (T*v) × Bits (T*v)
abbrev EndKey (r d T : ℕ) := MatrixKey (T*r) (d-1)
abbrev Key (v r d T : ℕ) := (Start v d T × EndKey r d T) × Keys v r T

def expand (k : Start v d T) (x : Bits d) : Blocks v T := pack.symm (affine k x)
def shrink (k : EndKey r d T) (x : Blocks r T) : Bits (d-1) := linear k (pack x)

theorem independent : Independent (expand (v := v) (d := d) (T := T)) where
  single x f := (affineLaw x (fun u => f (pack.symm u))).trans (avg_equiv pack.symm f)
  pair := by
    intro x z h f
    apply (pairLaw h (fun u w => f (pack.symm u) (pack.symm w))).trans
    simp only [avg_equiv]
    exact avg_equiv pack.symm (fun u => avg (f u))

theorem universal : Universal (shrink (r := r) (d := d) (T := T)) (rate (d-1)) :=
  fun _ _ h => collision (pack.injective.ne h) _

theorem blocks_card : (Fintype.card (Blocks v T) : ℝ) = 2^(T*v) := by
  rw [Fintype.card_congr (pack (d := v) (m := T))]; simp

variable (g : Bits v → Bits v)

def step (k : Key v r d T) (x : Bits d) : Bits (d-1) :=
  shrink k.1.2 (digest g k.2 (expand k.1.1 x))

def Exceptional (k : Key v r d T) (x : Bits d) : Prop :=
  Near (Accessible g k.2) (expand k.1.1) x ∨
    Alias (digest g k.2) (expand k.1.1) (shrink k.1.2) x

theorem first {x : Bits d} (sep : Separated g n r B) (eq : d+B = width v n) :
    avg (fun M : Keys v r (copies v n) => avg (fun a =>
      mark (Near (Accessible g M) (expand a) x))) ≤ 2 * rate n := by
  let L : ℝ := 2^B / 2^n
  apply (avg_mono (fun M => sparse_hit (show 0 ≤ L by unfold L; positivity)
    (Accessible g M) independent x)).trans
  rw [avg_add,avg_const]
  have e : (Fintype.card (Bits d) : ℝ) * (L / Fintype.card (Blocks v (copies v n))) = rate n := by
    rw [blocks_card,show copies v n * v = d+B from eq.symm,pow_add]
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,L,rate]
    field_simp
  rw [e,two_mul]
  apply add_le_add_left
  simpa only [L,div_lt_iff₀ (show (0:ℝ)<2^n by positivity)] using accessible_tail g sep

theorem last {x : Bits d} (sep : Separated g n r B) (positive : 0 < d)
    (eq : d+B = width v n) :
    avg (fun M : Keys v r (copies v n) => avg (fun a => avg (fun b : EndKey r d (copies v n) =>
      mark (Alias (digest g M) (expand a) (shrink b) x)))) ≤ 4 * rate n := by
  apply (avg_mono (fun M => sparse_alias universal (rate_pos _).le
    (show (0:ℝ)<2^(B+n) by positivity) independent (digest g M) x)).trans
  rw [avg_add,avg_const,avg_mul,avg_scale]
  have tail := fiber_tail g sep
  apply le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg _))
      (rate_pos _).le) _)
  rw [blocks_card,show copies v n * v = d+B from eq.symm,pow_add,pow_add]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,rate]
  have s : (2:ℝ)^d = 2^(d-1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel positive]
  rw [s]
  field_simp
  linarith

theorem exceptional {x : Bits d} (sep : Separated g n r B) (positive : 0 < d)
    (eq : d+B = width v n) :
    avg (fun k : Key v r d (copies v n) => mark (Exceptional g k x)) ≤ 6 * rate n := by
  let A (M : Keys v r (copies v n)) (a) := mark (Near (Accessible g M) (expand a) x)
  let C (M : Keys v r (copies v n)) (a) (b : EndKey r d (copies v n)) :=
    mark (Alias (digest g M) (expand a) (shrink b) x)
  rw [avg_pair,avg_comm]
  calc
    _ ≤ avg (fun M => avg fun a => avg fun b => A M a + C M a b) := by
      apply avg_mono
      intro M
      rw [avg_pair]
      apply avg_mono
      intro a
      apply avg_mono
      intro b
      by_cases p : Exceptional g ((a,b),M) x
      · rw [mark_yes p]
        rcases p with h | h
        · exact le_add_of_le_of_nonneg (mark_yes h).symm.le (mark_pos _)
        · exact le_add_of_nonneg_of_le (mark_pos _) (mark_yes h).symm.le
      · rw [mark_no p]
        exact add_nonneg (mark_pos _) (mark_pos _)
    _ ≤ _ := by
      simp only [avg_add,avg_const]
      exact (add_le_add (first g (x := x) sep eq) (last g (x := x) sep positive eq)).trans_eq
        (by ring)

theorem cases_of_match (k : Key v r d T) {x z : Bits d} (ne : x ≠ z)
    (matchKey : step g k z = step g k x) (ok : ¬ Exceptional g k x) :
    ∃ i : Fin T, hash g (k.2 i) (expand k.1.1 x i) = hash g (k.2 i) (expand k.1.1 z i) ∧
      Hard g r (expand k.1.1 x i) (expand k.1.1 z i) := by
  have same : digest g k.2 (expand k.1.1 x) = digest g k.2 (expand k.1.1 z) := by
    by_contra p
    exact ok (Or.inr ⟨z,Ne.symm p,matchKey⟩)
  by_contra! fail
  apply ok
  apply Or.inl
  refine ⟨z,ne,?_⟩
  intro i
  exact ⟨congrFun same i,fail i (congrFun same i)⟩

end
end OwfCommit.TargetReductionCore
