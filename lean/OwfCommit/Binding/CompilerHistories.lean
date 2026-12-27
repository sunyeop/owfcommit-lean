import OwfCommit.Binding.CompilerTarget
import OwfCommit.Commitment.TwoPhaseCommitment

/-!
# Weighted opening histories and hash collisions

The transcript fixes the digest and mask used to check a first-branch opening. Weighting the
reflected histories by their path probabilities bounds the total first-branch mass in terms
of the collision probability.
-/
namespace OwfCommit.CompilerTarget
open SourceRepairCost HonestOpening TwoPhaseCommitment
open scoped Classical ENNReal
noncomputable section

section Serialized
variable {H : Primitives} {n r₁ r₂ s r : ℕ} (S : CopySetup H n) (T : TreeCode H n r₁ r₂ s r)

def openedString : Option (Copy n) → Option (Bits (n+1))
  | some (.branch1 _ _ _ a _ _) => some a
  | _ => none

/-- Only the transcript fixes the mask and hash. The reflected and immediate
coordinate may contain different valid openings of the same transcript. -/
theorem checked_string {t : Transcript} {head : CopySetup.Header n S.keyWidth} {seed : Bits S.seedWidth} {p : Bool}
    (header : S.parseHeader (r₁ := r₁) t = some head) (first : head.second = false)
    (mask : S.recordedBranch1Mask (r₁ := r₁) t = some (seed,p))
    {w : Message} {copy : Copy n} (h : (S.copyCode T).decode t w = some copy) :
    ∃ x, openedString (some copy) = some x ∧ H.targetHash (List.ofFn head.key) (List.ofFn x) = head.hash ∧
      xor p (H.bitHash (List.ofFn seed) (List.ofFn x)) = copy.bit := by
  cases copy with
  | branch1 b k s' x y p' =>
    obtain ⟨hd,sd,hhd,_,rfl,rfl,hm,rfl,hh,hb⟩ := S.decoded_branch1 T h
    obtain rfl := Option.some.inj (hhd.symm.trans header)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hm.symm.trans mask))
    exact ⟨x,rfl,hh,by
      change xor p' _ = b
      rw [← hb]
      cases b <;> cases H.bitHash (List.ofFn sd) (List.ofFn x) <;> rfl⟩
  | branch2 b k x v₁ v₂ p₁ p₂ y tree =>
    obtain ⟨⟨f,hf,_⟩,_⟩ := S.decoded_branch2 T h
    simp [CopySetup.recordedFirst,header,first] at hf

def wireRow (h : ReflectedHistory) (normalized : h.alpha ≤ 1)
    (t : Transcript) (head : CopySetup.Header n S.keyWidth) (header : S.parseHeader (r₁ := r₁) t = some head)
    (seed : Bits S.seedWidth) (p : Bool)
    (mask : head.second = false → S.recordedBranch1Mask (r₁ := r₁) t = some (seed,p))
    (wire : Fin h.dim → Message)
    (support : ∀ b (v : OpeningSpace h.dim), v ∈ h.valid b → ∀ j, v j ≠ 0 →
      ∃ c, (S.copyCode T).decode t (wire j) = some c ∧ c.bit = b) :
    Readout (fun x : Bits (n+1) => H.targetHash (List.ofFn head.key) (List.ofFn x)) where
  history := h
  normalized := normalized
  first := !head.second
  digest := head.hash
  bit x := xor p (H.bitHash (List.ofFn seed) (List.ofFn x))
  string j := openedString ((S.copyCode T).decode t (wire j))
  checked := by
    intro hb b v hv j hj
    have first : head.second = false := by simpa using hb
    obtain ⟨c,dc,rfl⟩ := support b v hv j hj
    rw [dc]
    exact checked_string S T header first (mask first) dc

end Serialized

def scaled (h : ReflectedHistory) (p : ℝ) : ReflectedHistory :=
  { h with state := fun b => (Real.sqrt p : ℂ) • h.state b
           validState := fun b => (h.valid b).smul_mem _ (h.validState b) }

private theorem norm_scaled {d : ℕ} (v : OpeningSpace d) {p : ℝ} (hp : 0 ≤ p) :
    ‖(Real.sqrt p : ℂ) • v‖ ^ 2 = p * ‖v‖^2 := by
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp]

theorem scaled_alpha (h : ReflectedHistory) {p : ℝ} (hp : 0 ≤ p) :
    (scaled h p).alpha = p * h.alpha := by
  dsimp only [ReflectedHistory.alpha,scaled]
  rw [norm_scaled _ hp,norm_scaled _ hp,mul_add]

theorem scaled_transition (h : ReflectedHistory) {p : ℝ} (hp : 0 ≤ p) :
    (scaled h p).transition = p * h.transition := by
  dsimp only [ReflectedHistory.transition,ReflectedHistory.opposite,scaled]
  simp only [map_smul,← smul_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp,mul_add]

theorem scaled_gap (h : ReflectedHistory) {p : ℝ} (hp : 0 ≤ p) :
    (scaled h p).gap = p * h.gap := by
  dsimp only [ReflectedHistory.gap,scaled]
  simp only [← smul_add,map_smul,norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp,mul_add,mul_sub]

namespace Program
variable {X Key : Type} [Fintype X] [DecidableEq X] [Fintype Key] {hash : Key → X → Message}
  {C W : ℕ} (P : Program hash C W)
abbrev Path := Fin P.prefixes × Key × Fin P.suffixes
abbrev index := (Fintype.equivFin P.Path).symm

def weight (keys : PMF Key) (i : Fin C) (z : P.Path) : ℝ :=
  ((P.prefixLaw i) z.1).toReal * (keys z.2.1).toReal *
    ((P.continuation i z.1 z.2.1) z.2.2).toReal

omit [Fintype X] [DecidableEq X] [Fintype Key] in
theorem weight_nonneg (keys : PMF Key) (i : Fin C) (z : P.Path) : 0 ≤ P.weight keys i z := by
  unfold weight
  positivity

omit [Fintype X] [DecidableEq X] in
theorem sum_weight (keys : PMF Key) (i : Fin C) (f : Fin P.prefixes → Key → Fin P.suffixes → ℝ) :
    (∑ z : P.Path, P.weight keys i z * f z.1 z.2.1 z.2.2) = P.average keys i f := by
  simp only [Fintype.sum_prod_type,weight,average,expectation,Finset.mul_sum,mul_assoc]

def hit (i : Fin C) (z : P.Path) : Prop :=
  (P.row i z.1 z.2.1 z.2.2).first = true ↔ P.matched i z.1 z.2.1 z.2.2

def block (keys : PMF Key) (i : Fin C) (z : P.Path) : ReflectedHistory :=
  scaled (P.row i z.1 z.2.1 z.2.2).history (if P.hit i z then P.weight keys i z else 0)

def phase (i : Fin C) (z : P.Path) := (P.row i z.1 z.2.1 z.2.2).first

def transitionOn (one : Bool) (i : Fin C) (z : P.Path) :=
  if P.hit i z ∧ P.phase i z = one then (P.row i z.1 z.2.1 z.2.2).history.transition else 0

omit [Fintype X] [DecidableEq X] [Fintype Key] in
theorem block_mass (keys : PMF Key) (b : Bool) (i : Fin C) (z : P.Path) :
    (P.block keys i z).branchMass (P.phase i z) b = P.weight keys i z * P.transitionOn b i z := by
  have hp := P.weight_nonneg keys i z
  by_cases h : P.hit i z <;> by_cases q : P.phase i z = b <;>
    simp [block,ReflectedHistory.branchMass,transitionOn,h,q,scaled_transition _ hp,scaled_transition _ le_rfl]

theorem block_first (keys : PMF Key) [NeZero W] (i : Fin C) :
    (∑ j, (P.block keys i (P.index j)).branchMass (P.phase i (P.index j)) true) ≤
      (W : ℝ) * P.collision keys i := by
  rw [P.index.sum_comp (fun z => (P.block keys i z).branchMass (P.phase i z) true)]
  refine (Eq.trans ?_ (P.sum_weight keys i (P.hitOne i))).trans_le (P.branchOne keys i)
  apply Finset.sum_congr rfl
  intro z _
  rw [block_mass]
  by_cases b : (P.row i z.1 z.2.1 z.2.2).first = true <;>
    simp [transitionOn,phase,hit,hitOne,b]

end Program
end
end OwfCommit.CompilerTarget
