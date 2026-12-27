import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierTreeCalls
import OwfCommit.Circuits.AdaptiveControl.AdaptivePathLayout
import OwfCommit.Opening.OpeningFairCoins

/-! Canonical fair draws for the adaptive verifier. A sampled bit is the
measured outcome of one fresh Hadamard. Bits are read in `Fin.cons` order
and sender tape vectors are sliced in the published lexicographic edge order. -/
namespace OwfCommit.AdaptiveFairDraw

open ClassicalInteraction HamiltonianProtocol InstrumentComposition Matrix MatrixGuess
open AdaptivePath
open scoped BigOperators Classical ENNReal

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- The exact index used to read and write a bit in a canonical edge tape. -/
def edgeIndex (h : ℕ) : Fin (entries h) ≃ Edge h where
  toFun i := (edgeOrder h).get i
  invFun e := ⟨(edgeOrder h).idxOf e,List.idxOf_lt_length_of_mem (mem_edgeOrder e)⟩
  left_inv i := by
    apply (List.nodup_iff_injective_get.mp (ProtocolCost.edgeOrder_nodup h))
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_edgeOrder _))
  right_inv e := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_edgeOrder e))

def vectorEquiv (P : BitProtocol) (n h : ℕ) : Bits (entries h * P.senderCoins n) ≃ TapeVector P n h where
  toFun bits e i := bits (finProdFinEquiv ((edgeIndex h).symm e,i))
  invFun tape i :=
    let p := finProdFinEquiv.symm i
    tape (edgeIndex h p.1) p.2
  left_inv bits := by
    funext i
    simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv tape := by
    funext e i
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

@[simp] theorem vectorEquiv_at (P : BitProtocol) (n h : ℕ) (data : Bits (entries h * P.senderCoins n))
    (edge : Fin (entries h)) (coin : Fin (P.senderCoins n)) :
    vectorEquiv P n h data ((edgeOrder h).get edge) coin = data (finProdFinEquiv (edge,coin)) := by
  change data (finProdFinEquiv ((edgeIndex h).symm (edgeIndex h edge),coin)) = _
  rw [Equiv.symm_apply_apply]

open private OwfCommit.NPOnlineSchedule.uniform_succ_bind from OwfCommit.Arguments.Provers.OnlineSchedule
open private OwfCommit.FiniteGateSet.scale_square from OwfCommit.Circuits.Gates.FiniteGateSet
open FiniteGateSet (invSqrtTwo)

noncomputable section

def bit (d : ℕ) : Tree Bool d :=
  .step (fun i : Fin 2 => OpeningFairCoins.column d (finTwoEquiv i)) fun i => .leaf (finTwoEquiv i)

def bits (d : ℕ) : (w : ℕ) → Tree (Bits w) d
  | 0 => .leaf Fin.elim0
  | w+1 => (bit d).bind fun head => (bits d w).bind fun tail => .leaf (Fin.cons head tail)

def vector (P : BitProtocol) (n h d : ℕ) : Tree (TapeVector P n h) d :=
  (bits d (entries h * P.senderCoins n)).bind fun tape => .leaf (vectorEquiv P n h tape)

def permutation (h d : ℕ) : ℕ → Tree (Relabeling h) d
  | 0 => .leaf (Equiv.refl _)
  | trials+1 => (bits d (Nat.clog 2 h.factorial)).bind fun tape =>
    let i := PermutationDecoder.binary _ tape
    if fit : i.val < h.factorial then .leaf (PermutationDecoder.unrank h ⟨i.val,fit⟩)
    else permutation h d trials

/-- The sample weights act on every joint operator on the retained register
and reference. No assumption about the joint input state is required. -/
def Follows {Ω : Type} {d : ℕ} (T : Tree Ω d) (μ : PMF Ω) : Prop :=
  ∀ {r : ℕ} (o : Ω) (ρ : JointOperator d r), T.apply o ρ = (μ o).toReal • ρ

theorem follows_leaf {Ω : Type} (d : ℕ) (x : Ω) :
    Follows (Tree.leaf (d := d) x) (PMF.pure x) := by
  intro r o ρ
  by_cases same : x = o <;> simp [Tree.apply,PMF.pure_apply,same,eq_comm]

theorem follows_bind {Ω Ξ : Type} [Fintype Ω] {d : ℕ} {T : Tree Ω d} {μ : PMF Ω}
    {U : Ω → Tree Ξ d} {ν : Ω → PMF Ξ} (first : Follows T μ) (rest : ∀ x, Follows (U x) (ν x)) :
    Follows (T.bind U) (μ.bind ν) := by
  intro r z ρ
  rw [Tree.bind_apply,PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top (μ.apply_ne_top x) ((ν x).apply_ne_top z)),Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [first x ρ,AdaptiveVerifierTree.tree_smul,rest x z ρ,ENNReal.toReal_mul,smul_smul]

theorem bit_law (d : ℕ) : Follows (bit d) (PMF.uniformOfFintype Bool) := by
  intro r b ρ
  rw [bit,Tree.apply]
  let K (b : Bool) := extendReference d r (OpeningFairCoins.column d b)
  let term (x : Bool) := (Tree.leaf x).apply b (K x * ρ * (K x)ᴴ)
  change (∑ i, term (finTwoEquiv i)) = _
  rw [finTwoEquiv.sum_comp,Finset.sum_eq_single b,← sample_branch (PMF.uniformOfFintype Bool) b]
  · change (Tree.leaf b).apply b (K b * ρ * (K b)ᴴ) = ∑ _ : Fin 1, _
    simp only [Tree.apply,ite_true,Fintype.sum_unique,K,OpeningFairCoins.column_eq]
    rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _]
  · intro x _ off
    simp [term,Tree.apply,off]
  · simp

theorem bits_law (d w : ℕ) : Follows (bits d w) (PMF.uniformOfFintype (Bits w)) := by
  induction w with
  | zero =>
    have pure : PMF.uniformOfFintype (Bits 0) = PMF.pure Fin.elim0 := by
      ext x
      simp [PMF.uniformOfFintype_apply,PMF.pure_apply,Subsingleton.elim x Fin.elim0]
    rw [bits,pure]
    apply follows_leaf
  | succ w ih =>
    have draw : PMF.uniformOfFintype (Bits (w+1)) = (PMF.uniformOfFintype Bool).bind fun b =>
        (PMF.uniformOfFintype (Bits w)).bind fun t => PMF.pure (Fin.cons b t) := by
      rw [← OwfCommit.NPOnlineSchedule.uniform_succ_bind,PMF.bind_pure]
    rw [bits,draw]
    apply follows_bind (bit_law d)
    intro b
    apply follows_bind ih
    intro t
    apply follows_leaf

theorem vector_law (P : BitProtocol) (n h d : ℕ) : Follows (vector P n h d)
    (PMF.uniformOfFintype (TapeVector P n h)) := by
  rw [← PermutationDecoder.map_uniform (vectorEquiv P n h),vector]
  exact follows_bind (bits_law d _) (fun t => follows_leaf d (vectorEquiv P n h t))

theorem permutation_law (h d trials : ℕ) : Follows (permutation h d trials) (PermutationDecoder.fromBits h trials) := by
  induction trials with
  | zero => exact follows_leaf d (Equiv.refl _)
  | succ t ih =>
    rw [permutation,PermutationDecoder.fromBits]
    apply follows_bind (bits_law d _)
    intro tape
    dsimp only
    split
    · apply follows_leaf
    · exact ih

theorem bits_weight (d w : ℕ) {r : ℕ} (x : Bits w) (ρ : JointOperator d r) :
    (bits d w).apply x ρ = ((2 : ℝ)^w)⁻¹ • ρ := by
  rw [bits_law d w]
  simp [PMF.uniformOfFintype_apply]

theorem amplitude_square (w : ℕ) : star (invSqrtTwo^w) * invSqrtTwo^w = (((2 : ℝ)^w)⁻¹ : ℝ) := by
  have real : star invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _
  rw [star_pow,real,← mul_pow,OwfCommit.FiniteGateSet.scale_square,one_div,inv_pow]
  norm_num [Complex.ofReal_inv]

/-- Changing from the abstract enumeration to a physical fair draw gives
the same continuation on all public outcomes. This equality imposes no
implementation requirement on the abstract enumeration itself. -/
theorem replace_draw {Ω Ξ : Type} [Fintype Ω] {d r : ℕ} {T : Tree Ω d} {μ : PMF Ω}
    (ready : Follows T μ) (next : Ω → Tree Ξ d) (z : Ξ) (ρ : JointOperator d r) :
    (T.bind next).apply z ρ = ((AdaptiveVerifierTree.draw d μ).bind next).apply z ρ := by
  rw [Tree.bind_apply,Tree.bind_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [ready x ρ,AdaptiveVerifierTree.draw_apply]

theorem replace_permutation {Ξ : Type} (h d trials : ℕ) (next : Relabeling h → Tree Ξ d)
    {r : ℕ} (z : Ξ) (ρ : JointOperator d r) :
    ((permutation h d trials).bind next).apply z ρ =
      ((AdaptiveVerifierTree.permutation h d trials).bind next).apply z ρ := by
  rw [Tree.bind_apply,Tree.bind_apply]
  apply Finset.sum_congr rfl
  intro π _
  rw [permutation_law h d trials π ρ,AdaptiveVerifierTree.permutation_apply]

theorem follows_correct {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {d r : ℕ} {T : Tree Ω d} {μ : PMF Ω}
    (ready : Follows T μ) (next : Ω → Tree Ξ d) (J : Ω → Instrument Ξ d)
    (z : Ξ) (ρ : JointOperator d r)
    (rest : ∀ x (σ : JointOperator d r), (next x).apply z σ = (J x).branch z σ) :
    (T.bind next).apply z ρ = (mix μ J).branch z ρ :=
  (replace_draw ready next z ρ).trans (AdaptiveVerifierTree.draw_correct μ next J z ρ rest)

theorem bit_bits_le (d : ℕ) : (bit d).bits ≤ 1 := by
  unfold bit
  exact (Tree.bits_step_le _ _ 0 (fun _ => by simp)).trans (by decide)

theorem bits_bits_le (d w : ℕ) : (bits d w).bits ≤ w := by
  induction w with
  | zero => simp [bits]
  | succ w ih =>
    rw [bits]
    have tail (b : Bool) : ((bits d w).bind fun t => (Tree.leaf (Fin.cons b t) : Tree (Bits (w+1)) d)).bits ≤ w :=
      (Tree.bits_bind_le _ _ 0 (fun _ => by simp)).trans (by simpa only [Nat.add_zero] using ih)
    have size := Tree.bits_bind_le (bit d) _ w tail
    exact size.trans (by have := bit_bits_le d; omega)

theorem vector_bits_le (P : BitProtocol) (n h d : ℕ) :
    (vector P n h d).bits ≤ entries h * P.senderCoins n := by
  unfold vector
  exact (Tree.bits_bind_le _ _ 0 (fun _ => by simp)).trans (by
    simpa only [Nat.add_zero] using bits_bits_le d (entries h * P.senderCoins n))

theorem permutation_bits_le (h d trials : ℕ) :
    (permutation h d trials).bits ≤ trials * Nat.clog 2 h.factorial := by
  induction trials with
  | zero => simp [permutation]
  | succ t ih =>
    let w := Nat.clog 2 h.factorial
    rw [permutation]
    refine (Tree.bits_bind_le _ _ (t*w) (fun tape => ?_)).trans ?_
    · dsimp only
      split
      · simp
      · exact ih
    · calc
        _ ≤ w+t*w := Nat.add_le_add_right (bits_bits_le d w) _
        _ = (t+1)*w := by rw [Nat.succ_mul,Nat.add_comm]

end
end OwfCommit.AdaptiveFairDraw
