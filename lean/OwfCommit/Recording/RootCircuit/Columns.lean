import OwfCommit.Recording.TrialWires.Layout
import OwfCommit.Recording.HeavySources.CommonWorkspace

/-! Coherent trial columns with exact Kraus labels. The unused labels
of a padded root family contribute zero columns. Classical choices keep
the original path index, even when different paths agree on the output. -/
namespace OwfCommit.RootCircuitColumns

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)
open TrialWireLayout (Recorded)
open CoherentSimulationPad (zeros port)
open ProverResponseLaw (insert)
open InstrumentComposition HeavyCommonWorkspace
open private OwfCommit.HeavyCommonWorkspace.coords OwfCommit.HeavyCommonWorkspace.extra
  from OwfCommit.Recording.HeavySources.CommonWorkspace
open private OwfCommit.InstrumentComposition.pathIndex OwfCommit.InstrumentComposition.paths
  OwfCommit.InstrumentComposition.amplitude from OwfCommit.Quantum.InstrumentComposition
open scoped Classical

noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d p k : ℕ} {X Z : Type} [Fintype X] [Fintype Z]
    (J : Instrument X d) (dim : 2^p = d)

abbrev Ports (J : Instrument X d) (k : ℕ) := (x : X) → Fin (J.rank x) → Bits k

def At (input : Bits k) (tag : Ports J k) (W : Word (p+k)) : Prop :=
  run W * insert (port dim input) =
    ∑ x, ∑ j, insert (port dim (tag x j)) * J.kraus x j

theorem recorded (tag : (Σ x, Fin (J.rank x)) ↪ Bits k)
    (W : Word (p+k)) (h : At J dim (zeros k) (fun x j => tag ⟨x,j⟩) W) :
    Recorded J dim tag W := h

theorem padded (width : X → ℕ) (fits : ∀ x, J.rank x ≤ width x) (input : Bits k)
    (tag : Ports (pad J width fits) k) (W : Word (p+k))
    (h : At J dim input
      (fun x j => tag x (OwfCommit.HeavyCommonWorkspace.coords J width fits x (.inl j))) W) :
    At (pad J width fits) dim input tag W := by
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro x _
  symm
  change (∑ j : Fin (width x), insert (port dim (tag x j)) *
    OwfCommit.HeavyCommonWorkspace.extra J width fits x j) = _
  rw [← (OwfCommit.HeavyCommonWorkspace.coords J width fits x).sum_comp,
    Fintype.sum_sum_type]
  simp [OwfCommit.HeavyCommonWorkspace.extra]

theorem prefix_of_native {P : Type} [Fintype P] (family : P → Instrument X d) (q : P)
    (tag : (Σ x, Fin ((atPrefix family q).rank x)) ↪ Bits k) (W : Word (p+k))
    (h : At (family q) dim (zeros k) (fun x j => tag ⟨x,
      OwfCommit.HeavyCommonWorkspace.coords (family q) (common family) (rank_le family q) x (.inl j)⟩) W) :
    Recorded (atPrefix family q) dim tag W :=
  recorded _ _ tag W (padded _ _ (common family) (rank_le family q) _ _ _ h)

def child (next : X → Instrument Z d) (tag : Ports (thenBranch J next) k)
    (x : X) (j : Fin (J.rank x)) : Ports (next x) k :=
  fun z i => tag z (OwfCommit.InstrumentComposition.pathIndex J next z ⟨x,j,i⟩)

private theorem sum_child (next : X → Instrument Z d) (tag : Ports (thenBranch J next) k)
    (z : Z) :
    (∑ i, insert (port dim (tag z i)) * (thenBranch J next).kraus z i) =
      ∑ x, ∑ j, ∑ a, insert (port dim (child J next tag x j z a)) *
        ((next x).kraus z a * J.kraus x j) := by
  change (∑ i : Fin (Fintype.card (OwfCommit.InstrumentComposition.paths J next z)),
    let p := (OwfCommit.InstrumentComposition.pathIndex J next z).symm i
    insert (port dim (tag z i)) * ((next p.1).kraus z p.2.2 * J.kraus p.1 p.2.1)) = _
  rw [← (OwfCommit.InstrumentComposition.pathIndex J next z).sum_comp]
  trans (∑ p : Σ x, Fin (J.rank x) × Fin ((next x).rank z),
    insert (port dim (child J next tag p.1 p.2.1 z p.2.2)) *
      ((next p.1).kraus z p.2.2 * J.kraus p.1 p.2.1))
  · apply Finset.sum_congr rfl
    intro p _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]


theorem then_at (next : X → Instrument Z d) (input : Bits k) (mid : Ports J k)
    (tag : Ports (thenBranch J next) k) (U V : Word (p+k))
    (first : At J dim input mid U)
    (later : ∀ x j, At (next x) dim (mid x j) (child J next tag x j) V) :
    At (thenBranch J next) dim input tag (U ++ V) := by
  unfold At at *
  rw [run_append,Matrix.mul_assoc,first]
  simp_rw [sum_child J dim next tag]
  conv_rhs => rw [Finset.sum_comm]
  simp only [Matrix.mul_sum,← Matrix.mul_assoc,later,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  exact Finset.sum_comm

theorem mix_at (μ : PMF X) (next : X → Instrument Z d) (input : Bits k) (mid : X → Bits k)
    (tag : Ports (mix μ next) k) (U V : Word (p+k))
    (first : run U * insert (port dim input) =
      ∑ x, (Real.sqrt (μ x).toReal : ℂ) • insert (port dim (mid x)))
    (later : ∀ x, At (next x) dim (mid x) (child (sample μ d) next tag x (0 : Fin 1)) V) :
    At (mix μ next) dim input tag (U ++ V) := by
  apply then_at (sample μ d) dim next input (fun x _ => mid x) tag U V
  · unfold At
    simp only [sample,Fintype.sum_unique,Matrix.mul_smul,Matrix.mul_one,
      OwfCommit.InstrumentComposition.amplitude,first]
  · intro x j
    have eq : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [eq]
    exact later x

theorem halt_at (x : X) (tag : Ports (TrialDilation.halt x d) k) :
    At (TrialDilation.halt x d) dim (tag x (0 : Fin 1)) tag [] := by
  unfold At
  simp only [TrialDilation.halt,SimulatorCost.run,Fintype.sum_unique,Matrix.one_mul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ ne
    simp [ne]
  · simp


end
end OwfCommit.RootCircuitColumns
