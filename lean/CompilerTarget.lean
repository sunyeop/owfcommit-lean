import MainTheorem
import SourceRepairCost

/-! The target-collision algorithm of the stopped-copy compiler. Its private
list position is selected before the key. An accepted opening is read either
immediately or after the opposite-bit projection, depending on the selected
string and the bit already measured. -/
namespace OwfCommit.CompilerTarget

open SourceRepairCost
open scoped Classical ENNReal
noncomputable section

private def withFailure {Y : Type} [Fintype Y] (p : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (total : ∑ y, p y ≤ 1) : PMF (Option Y) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (o.elim (1 - ∑ y, p y) p)) (by
    rw [Fintype.sum_option]
    simp only [Option.elim_none,Option.elim_some]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp y),
      ← ENNReal.ofReal_add (sub_nonneg.mpr total) (Finset.sum_nonneg (fun y _ => hp y)),
      sub_add_cancel,ENNReal.ofReal_one])

variable {X Key : Type} [Fintype X] [DecidableEq X]

/-- Reading a coordinate in either verified bit space returns a valid first
branch opening with the public hash and the bit specified by the saved mask. -/
structure Readout (hash : X → Message) where
  history : ReflectedHistory
  normalized : history.alpha ≤ 1
  first : Bool
  digest : Message
  bit : X → Bool
  string : Fin history.dim → Option X
  checked : first = true → ∀ b (v : OpeningSpace history.dim), v ∈ history.valid b →
    ∀ j, v j ≠ 0 → ∃ x, string j = some x ∧ hash x = digest ∧ bit x = b

namespace Readout
variable {hash : X → Message} (R : Readout hash)

def vector (a : X) (b : Bool) :=
  if b = R.bit a then R.history.opposite b else R.history.state b

private theorem opposite_le (h : ReflectedHistory) (b : Bool) : ‖h.opposite b‖ ^ 2 ≤ ‖h.state b‖ ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  simpa only [ReflectedHistory.opposite,norm_neg,LinearIsometryEquiv.norm_map] using
    (h.valid (!b)).norm_starProjection_apply_le (-(h.accept.reflection (h.state b)))

omit [Fintype X] [DecidableEq X] in
theorem vector_bounds (a : X) : R.history.transition ≤ ∑ b, ‖R.vector a b‖ ^ 2 ∧
    (∑ b, ‖R.vector a b‖ ^ 2) ≤ R.history.alpha := by
  have lo (b : Bool) : ‖R.history.opposite b‖^2 ≤ ‖R.vector a b‖^2 := by
    unfold vector
    split
    · exact le_rfl
    · exact opposite_le _ _
  have hi (b : Bool) : ‖R.vector a b‖^2 ≤ ‖R.history.state b‖^2 := by
    unfold vector
    split
    · exact opposite_le _ _
    · exact le_rfl
  simpa only [Fintype.sum_bool,ReflectedHistory.transition,ReflectedHistory.alpha,add_comm] using
    And.intro (Finset.sum_le_sum (s := Finset.univ) (fun b _ => lo b))
      (Finset.sum_le_sum (s := Finset.univ) (fun b _ => hi b))

def born (a : X) (j : Bool × Fin R.history.dim) := ‖R.vector a j.1 j.2‖^2
omit [Fintype X] [DecidableEq X] in
theorem sum_born (a : X) : (∑ j, R.born a j) = ∑ b, ‖R.vector a b‖^2 := by
  simp only [Fintype.sum_prod_type,born,EuclideanSpace.norm_sq_eq]

def read (a : X) : PMF (Option X) :=
  (withFailure (R.born a) (fun _ => sq_nonneg _) ((R.sum_born a).trans_le
    ((R.vector_bounds a).2.trans R.normalized))).map (fun o => o.bind fun j => R.string j.2)

omit [Fintype X] [DecidableEq X] in
theorem valid_output (a : X) (hc : R.first = true) (ha : hash a = R.digest)
    (b : Bool) (j : Fin R.history.dim) (hv : R.vector a b j ≠ 0) :
    ∃ x, R.string j = some x ∧ x ≠ a ∧ hash x = hash a := by
  by_cases he : b = R.bit a
  · rw [vector, ite_eq_left he] at hv
    have mem : R.history.opposite b ∈ R.history.valid (!b) := Submodule.starProjection_apply_mem ..
    obtain ⟨x,hx,hy,hb⟩ := R.checked hc (!b) (R.history.opposite b) mem j hv
    refine ⟨x,hx,?_,hy.trans ha.symm⟩
    rintro rfl
    have h : b = !b := he.trans hb
    cases b <;> contradiction
  · rw [vector, ite_eq_right he] at hv
    obtain ⟨x,hx,hy,hb⟩ := R.checked hc b _ (R.history.validState b) j hv
    exact ⟨x,hx,(fun e => he (hb.symm.trans (congrArg R.bit e))),hy.trans ha.symm⟩

end Readout

def accepts (hash : X → Message) (a : X) (o : Option X) : Bool :=
  o.any (fun x => decide (x ≠ a ∧ hash x = hash a))

private def indicator (b : Bool) : ℝ := if b then 1 else 0

theorem Readout.transition_le_read {hash : X → Message} (R : Readout hash) (a : X)
    (hc : R.first = true) (ha : hash a = R.digest) :
    R.history.transition ≤ expectation (R.read a) (indicator ∘ accepts hash a) := by
  rw [Readout.read,expectation_map]
  change _ ≤ ∑ o, _ * _
  rw [Fintype.sum_option]
  simp only [Function.comp_apply,Option.bind_none,accepts,Option.any_none,indicator,
    Bool.false_eq_true,ite_false,mul_zero,zero_add,Option.bind_some]
  refine (R.vector_bounds a).1.trans_eq ((R.sum_born a).symm.trans ?_)
  apply Finset.sum_congr rfl
  rintro ⟨b,j⟩ _
  by_cases hz : R.vector a b j = 0
  · simp [withFailure,PMF.ofFintype_apply,Readout.born,hz]
  · obtain ⟨x,hx,ne,hashed⟩ := R.valid_output a hc ha b j hz
    simp [withFailure,PMF.ofFintype_apply,hx,ne,hashed,ENNReal.toReal_ofReal (show 0 ≤ R.born a (b,j) from sq_nonneg _)]

variable {copies W : ℕ} {hash : Key → X → Message}

/-- The prefix and its list are prepared before the challenge key is sampled.
The private position is never passed to the honest continuation. -/
structure Program (hash : Key → X → Message) (copies W : ℕ) where
  prefixes : ℕ
  suffixes : ℕ
  prefixLaw : Fin copies → PMF (Fin prefixes)
  list : Fin copies → Fin prefixes → Fin W → Option X
  dummy : X
  continuation : Fin copies → Fin prefixes → Key → PMF (Fin suffixes)
  row : Fin copies → Fin prefixes → (k : Key) → Fin suffixes → Readout (hash k)

namespace Program
variable (P : Program hash copies W) [NeZero copies] [NeZero W] [Fintype Key]

abbrev Memory := Fin copies × Fin P.prefixes × Fin W
def target (m : P.Memory) : X := (P.list m.1 m.2.1 m.2.2).getD P.dummy

def first : PMF (X × P.Memory) :=
  (PMF.uniformOfFintype (Fin copies)).bind fun i =>
    (P.prefixLaw i).bind fun c => (PMF.uniformOfFintype (Fin W)).map fun l =>
      let m : P.Memory := (i,c,l)
      (P.target m,m)

def respond (k : Key) (a : X) (m : P.Memory) (j : Fin P.suffixes) : PMF (Option X) :=
  let R := P.row m.1 m.2.1 k j
  if P.list m.1 m.2.1 m.2.2 = some a ∧ R.first = true ∧ hash k a = R.digest then
    R.read a else PMF.pure none

def second (k : Key) (a : X) (m : P.Memory) : PMF (Option X) :=
  (P.continuation m.1 m.2.1 k).bind (P.respond k a m)

def game (keys : PMF Key) : PMF Bool :=
  P.first.bind fun (a,m) => keys.bind fun k => (P.second k a m).map (accepts (hash k) a)

def matched (i : Fin copies) (c : Fin P.prefixes) (k : Key) (j : Fin P.suffixes) : Prop :=
  ∃ l a, P.list i c l = some a ∧ hash k a = (P.row i c k j).digest

def hitOne (i : Fin copies) (c : Fin P.prefixes) (k : Key) (j : Fin P.suffixes) : ℝ :=
  if (P.row i c k j).first = true ∧ P.matched i c k j then (P.row i c k j).history.transition else 0

def attempt (i : Fin copies) (c : Fin P.prefixes) (k : Key) (j : Fin P.suffixes) (l : Fin W) : ℝ :=
  let m : P.Memory := (i,c,l)
  expectation (P.respond k (P.target m) m j) (indicator ∘ accepts (hash k) (P.target m))

omit [NeZero copies] [NeZero W] [Fintype Key] in
theorem hitOne_le (i : Fin copies) (c : Fin P.prefixes) (k : Key) (j : Fin P.suffixes) :
    P.hitOne i c k j ≤ ∑ l, P.attempt i c k j l := by
  have nonneg (l : Fin W) : 0 ≤ P.attempt i c k j l :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by
      unfold Function.comp indicator; split <;> norm_num))
  unfold hitOne
  split
  · rename_i h
    obtain ⟨phase,l,a,entry,hm⟩ := h
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => nonneg l) (Finset.mem_univ l))
    simpa only [attempt,target,respond,entry,Option.getD_some,phase,hm,true_and,and_true,ite_true]
      using (P.row i c k j).transition_le_read a phase hm
  · exact Finset.sum_nonneg fun l _ => nonneg l

def average (keys : PMF Key) (i : Fin copies)
    (value : Fin P.prefixes → Key → Fin P.suffixes → ℝ) : ℝ :=
  expectation (P.prefixLaw i) fun c => expectation keys fun k =>
    expectation (P.continuation i c k) (value c k)

def collision (keys : PMF Key) (i : Fin copies) : ℝ :=
  P.average keys i (fun c k j => ∑ l, P.attempt i c k j l) / (W : ℝ)

omit [NeZero copies] in
theorem branchOne (keys : PMF Key) (i : Fin copies) :
    P.average keys i (P.hitOne i) ≤ (W : ℝ) * P.collision keys i := by
  have hw : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
  rw [collision,mul_div_cancel₀ _ hw]
  unfold average expectation
  refine Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  refine Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (P.hitOne_le i c k j) ENNReal.toReal_nonneg)

private theorem meanUniform {Y : Type} [Fintype Y] [Nonempty Y] (g : Y → ℝ) :
    expectation (PMF.uniformOfFintype Y) g = (∑ y,g y) / Fintype.card Y := by
  simp only [expectation,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← Finset.mul_sum,div_eq_inv_mul]

private theorem score_true (μ : PMF Bool) : expectation μ indicator = (μ true).toReal := by
  simp [expectation,indicator]

private theorem mean_sum {Y L : Type} [Fintype Y] [Fintype L] (μ : PMF Y) (f : L → Y → ℝ) :
    (∑ l, expectation μ (f l)) = expectation μ (fun y => ∑ l, f l y) := by
  simp only [expectation,Finset.mul_sum]
  exact Finset.sum_comm

private theorem mean_div {Y : Type} [Fintype Y] (μ : PMF Y) (f : Y → ℝ) (d : ℝ) :
    expectation μ (fun y => f y / d) = expectation μ f / d := by
  simp only [expectation,mul_div_assoc,Finset.sum_div]

theorem game_true (keys : PMF Key) :
    (P.game keys true).toReal = (∑ i, P.collision keys i) / (copies : ℝ) := by
  rw [← score_true,game,expectation_bind,first,expectation_bind,meanUniform,Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [expectation_bind,expectation_map,meanUniform,Fintype.card_fin,second]
  change expectation (P.prefixLaw i) (fun c => (∑ l : Fin W, expectation keys
    (fun k => expectation (P.continuation i c k) (fun j => P.attempt i c k j l))) / (W : ℝ)) = _
  simp only [mean_sum,mean_div,collision,average]

end Program

end
end OwfCommit.CompilerTarget
