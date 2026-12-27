import OwfCommit.Circuits.AdaptiveControl.AdaptivePath
import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierBranch

/-! Tree nodes for the verifier's loaded physical words and their actual
public reports. Only a fresh environment outcome indexes a physical call. -/
namespace OwfCommit.AdaptiveVerifierTree

open ClassicalInteraction HamiltonianProtocol InstrumentComposition Matrix ProverInstruments AdaptivePath
open AdaptiveVerifierProgram AdaptiveVerifierQuery SharedOpening
open scoped BigOperators Classical ENNReal

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open private OwfCommit.AdaptiveVerifierProgram.replyLabel from OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierProgram
open private OwfCommit.ActiveVerifier.pure_branch from OwfCommit.Arguments.Verifiers.ActiveVerifier

def slices {d : ℕ} (W : Word d d) : Fin (2^W.env) → Operator d :=
  MeasuredGateError.kraus d (2^W.env) W.columns

def replyCall (A : Program) (q : Query) : Tree (Option (↥(alphabet A q.round.n))) q.round.d :=
  match load A q with
  | none => .leaf none
  | some W => .step (slices W) fun i => .leaf (OwfCommit.AdaptiveVerifierProgram.replyLabel A q W i)

def challengeCall (A : Program) (q : Query) : Tree (Option Bool) q.round.d :=
  match load A q with
  | none => .leaf none
  | some W => .step (slices W) fun i => .leaf (challengeBit ((measure A q W).report i))

def terminalCall (A : Program) (q : Query) : Tree Unit q.round.d :=
  match load A q with
  | none => .leaf ()
  | some W => .step (slices W) fun _ => .leaf ()

private theorem measured_slice (A : Program) (q : Query) (W : Word q.round.d q.round.d)
    (i : Fin (2^W.env)) {r : ℕ} (ρ : JointOperator q.round.d r) :
    (measure A q W).instrument.branch i ρ =
      let K := extendReference q.round.d r (slices W i)
      K * ρ * Kᴴ := by
  change (∑ _ : Fin 1, _ ) = _
  rw [Fintype.sum_unique]
  rfl

private theorem replyLabel_value (A : Program) (q : Query) (W : Word q.round.d q.round.d)
    (i : Fin (2^W.env)) :
    (OwfCommit.AdaptiveVerifierProgram.replyLabel A q W i).map Subtype.val =
      ((measure A q W).report i).map Prod.fst := by
  unfold OwfCommit.AdaptiveVerifierProgram.replyLabel
  split <;> simp_all

theorem replyCall_apply (A : Program) (q : Query) {r : ℕ} (ρ : JointOperator q.round.d r)
    (z : Option (↥(alphabet A q.round.n))) : (replyCall A q).apply z ρ = (reply A q).branch z ρ := by
  cases found : load A q with
  | none =>
    rw [replyCall,found,Tree.apply,reply,found,OwfCommit.ActiveVerifier.pure_branch]
    simp only [eq_comm]
  | some W =>
    rw [replyCall,found,Tree.apply,reply_branch A q found]
    apply Finset.sum_congr rfl
    intro i _
    rw [Tree.apply,measured_slice]
    have erase : Function.Injective (Option.map (Subtype.val : ↥(alphabet A q.round.n) → Message)) := by
      intro a b same
      cases a <;> cases b <;> simp_all
    simp only [← replyLabel_value,erase.eq_iff,eq_comm]

theorem challengeCall_apply (A : Program) (q : Query) {r : ℕ} (ρ : JointOperator q.round.d r)
    (z : Option Bool) : (challengeCall A q).apply z ρ = (challenge A q).branch z ρ := by
  cases found : load A q with
  | none =>
    rw [challengeCall,found,Tree.apply,challenge,found,OwfCommit.ActiveVerifier.pure_branch]
    simp only [eq_comm]
  | some W =>
    rw [challengeCall,found,Tree.apply,challenge_branch A q found]
    apply Finset.sum_congr rfl
    intro i _
    rw [Tree.apply,measured_slice]
    simp only [eq_comm]

theorem terminalCall_apply (A : Program) (q : Query) {r : ℕ} (ρ : JointOperator q.round.d r) (z : Unit) :
    (terminalCall A q).apply z ρ = (terminal A q).branch z ρ := by
  cases z
  cases found : load A q with
  | none => simp [terminalCall,terminal,found,Tree.apply]
  | some W =>
    rw [terminalCall,found,Tree.apply,terminal_branch A q found]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Tree.apply,ite_true]
    rfl

/-- A finite classical sample is a Kraus split with one identity multiple
per sample. Its continuation has the actual sampled value. -/
def draw {Ω : Type} [Fintype Ω] (d : ℕ) (μ : PMF Ω) : Tree Ω d :=
  let e := Fintype.equivFin Ω
  .step (fun i => (sample μ d).kraus (e.symm i) (0 : Fin 1)) fun i => .leaf (e.symm i)

theorem draw_apply {Ω : Type} [Fintype Ω] (d : ℕ) (μ : PMF Ω) {r : ℕ}
    (z : Ω) (ρ : JointOperator d r) : (draw d μ).apply z ρ = (μ z).toReal • ρ := by
  rw [draw,Tree.apply]
  let e := Fintype.equivFin Ω
  let go (x : Ω) := (Tree.leaf x).apply z
    (extendReference d r ((sample μ d).kraus x (0 : Fin 1)) * ρ *
      (extendReference d r ((sample μ d).kraus x (0 : Fin 1)))ᴴ)
  change (∑ i, go (e.symm i)) = _
  rw [e.symm.sum_comp,Finset.sum_eq_single z]
  · change (if z = z then _ else 0) = _
    rw [ite_eq_left rfl,← sample_branch μ z]
    change _ = ∑ _ : Fin 1, _
    rw [Fintype.sum_unique]
    rfl
  · intro x _ different
    simp [go,Tree.apply,different]
  · simp

theorem bind_correct {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {d r : ℕ} (initial : Tree Ω d)
    (I : Instrument Ω d) (next : Ω → Tree Ξ d) (J : Ω → Instrument Ξ d) (z : Ξ) (ρ : JointOperator d r)
    (first : ∀ x, initial.apply x ρ = I.branch x ρ)
    (rest : ∀ x (σ : JointOperator d r), (next x).apply z σ = (J x).branch z σ) :
    (initial.bind next).apply z ρ = (thenBranch I J).branch z ρ := by
  rw [Tree.bind_apply,thenBranch_branch]
  simp only [first,rest]

theorem draw_correct {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] {d r : ℕ} (μ : PMF Ω)
    (next : Ω → Tree Ξ d) (J : Ω → Instrument Ξ d) (z : Ξ) (ρ : JointOperator d r)
    (rest : ∀ x (σ : JointOperator d r), (next x).apply z σ = (J x).branch z σ) :
    ((draw d μ).bind next).apply z ρ = (mix μ J).branch z ρ := by
  apply bind_correct _ (sample μ d) _ _ _ _ (fun x => ?_) rest
  rw [draw_apply,sample_branch]

theorem tree_smul {Ω : Type} {d r : ℕ} (T : Tree Ω d) (z : Ω) (s : ℝ) (ρ : JointOperator d r) :
    T.apply z (s • ρ) = s • T.apply z ρ := by
  induction T generalizing ρ with
  | leaf x => by_cases same : x = z <;> simp [Tree.apply,same]
  | step K next ih => simp only [Tree.apply,Matrix.mul_smul,Matrix.smul_mul,ih,Finset.smul_sum]

theorem draw_bind_apply {Ω Ξ : Type} [Fintype Ω] {d r : ℕ} (μ : PMF Ω)
    (next : Ω → Tree Ξ d) (z : Ξ) (ρ : JointOperator d r) :
    ((draw d μ).bind next).apply z ρ = ∑ x, (μ x).toReal • (next x).apply z ρ := by
  rw [Tree.bind_apply]
  simp only [draw_apply,tree_smul]

/-- Each sampler attempt consumes one uniform bit tape. Rejecting the
last tape returns the identity permutation, as in `fromBits`. -/
def permutation (h d : ℕ) : ℕ → Tree (Relabeling h) d
  | 0 => .leaf (Equiv.refl _)
  | trials+1 => (draw d (PMF.uniformOfFintype (Bits (Nat.clog 2 h.factorial)))).bind fun tape =>
    let i := PermutationDecoder.binary _ tape
    if fit : i.val < h.factorial then .leaf (PermutationDecoder.unrank h ⟨i.val,fit⟩)
    else permutation h d trials

private theorem leaf_pure {Ω : Type} {d r : ℕ} (o z : Ω) (ρ : JointOperator d r) :
    (Tree.leaf o : Tree Ω d).apply z ρ = ((PMF.pure o) z).toReal • ρ := by
  by_cases same : o = z <;> simp [Tree.apply,PMF.pure_apply,same,eq_comm]

theorem permutation_apply (h d trials : ℕ) {r : ℕ} (z : Relabeling h) (ρ : JointOperator d r) :
    (permutation h d trials).apply z ρ = ((PermutationDecoder.fromBits h trials) z).toReal • ρ := by
  induction trials with
  | zero => exact leaf_pure _ _ _
  | succ t ih =>
    let p := PMF.uniformOfFintype (Bits (Nat.clog 2 h.factorial))
    let k (x : Bits (Nat.clog 2 h.factorial)) : PMF (Relabeling h) :=
      let i := PermutationDecoder.binary _ x
      if fit : i.val < h.factorial then PMF.pure (PermutationDecoder.unrank h ⟨i.val,fit⟩)
      else PermutationDecoder.fromBits h t
    rw [permutation,draw_bind_apply]
    change _ = (((p.bind k) z).toReal • ρ)
    rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum (fun x _ =>
      ENNReal.mul_ne_top (p.apply_ne_top x) ((k x).apply_ne_top z)),Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.toReal_mul,← smul_smul]
    dsimp only [k]
    split
    · rw [leaf_pure]
    · rw [ih]

end
end OwfCommit.AdaptiveVerifierTree
