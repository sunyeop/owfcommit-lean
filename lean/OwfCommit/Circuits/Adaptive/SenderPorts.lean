import OwfCommit.Circuits.Control.DeferAction
import OwfCommit.Simulation.CompiledViews

/-!
# Adaptive sender initialization, nonselective preparation and binary readout

The source channels are defined by the original history operators.
The physical port has two extra measured bits. Every index outside
the image of a source history has zero Kraus operator, so the label
on such indices is unrestricted. Both the nonselective channel and
the binary instrument preserve the complete joint output with an
arbitrary reference system.
-/
namespace OwfCommit.AdaptiveSender

open Matrix ClassicalInteraction ProverInstruments
open CircuitDefer (Program Valid path complete port operator record suffix suffix_injective
  operator_outside operator_record)
open FiniteGateSet (basis)
open CircuitModel (Port)
open MeasuredGateError (channel initialized channel_apply)
open SharedOpening (blankState)
open InverterGateError (evolve)
open NativeSenderOpening (readEffect)
open OutputChannel (Channel)
open ProverResponseLaw (insert)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
set_option maxRecDepth 2500

variable {q s : ℕ} (A : Program q s) (ok : Valid A)

/-- Forget the classical history while keeping the original data qubits. -/
def discard : Channel (2^q) (2^q) where
  rank := 2^s
  kraus i := path A ((basis s).symm i)
  complete := ((basis s).symm.sum_comp (fun h => (path A h)ᴴ * path A h)).trans
    (complete A ok)

/-- The initial memory is obtained from the all-zero data register. -/
def initial : State (2^q) := evolve (discard A ok) (blankState 0)

/-- A history contributes its Kraus operator to exactly one answer.
Distinct histories giving the same answer are summed incoherently. -/
def binary (t : Bits s → Bool) : Instrument Bool (2^q) where
  rank _ := 2^s
  kraus b i := if t ((basis s).symm i) = b then path A ((basis s).symm i) else 0
  complete := by
    rw [Fintype.sum_bool,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (discard A ok).complete
    intro i _
    cases t ((basis s).symm i) <;> simp [discard]

include ok in
/-- The change of index is valid for every contribution vanishing
on a zero Kraus operator. It preserves zero-probability histories. -/
private theorem sum_paths {M : Type} [AddCommMonoid M]
    (F : Fin (2^(s+2)) → Operator (2^q) → M) (zero : ∀ i, F i 0 = 0) :
    (∑ u, F u (operator A u)) =
      ∑ i : Fin (2^s), F (record ((basis s).symm i)) (path A ((basis s).symm i)) := by
  let f (u : Fin (2^(s+2))) := F u (operator A u)
  have restrict : (∑ u, f u) = ∑ u ∈ Finset.univ.image (suffix (s := s)), f u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ missing
    have bad : u ∉ Set.range record := by
      rintro ⟨h,rfl⟩
      apply missing
      exact Finset.mem_image.mpr ⟨basis s h,Finset.mem_univ _,by simp [suffix]⟩
    change F u (operator A u) = 0
    rw [operator_outside A ok u bad,zero]
  rw [restrict,Finset.sum_image (suffix_injective s).injOn]
  simp only [f,suffix,operator_record A ok]

theorem discard_eq (ρ : Operator (2^q)) :
    (port A).discard.apply ρ = (discard A ok).apply ρ :=
  sum_paths A ok (fun _ K => K * ρ * Kᴴ) (by simp)

theorem pullback_eq (T : Operator (2^q)) :
    (port A).discard.pullback T = (discard A ok).pullback T :=
  sum_paths A ok (fun _ K => Kᴴ * T * K) (by simp)

open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

/-- Initializing a single zero column is equivalent to applying the
full channel to the zero basis density. This holds for any port. -/
theorem initial_density {d : ℕ} [NeZero d] (B : Port d) :
    B.initial.density = B.discard.apply (blankState 0).density := by
  let z : Fin 1 ↪ Fin d := ⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩
  have density : (blankState (0 : Fin d)).density = insert z * (insert z)ᴴ := by
    ext i j : 1
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [Matrix.mul_apply,ProverResponseLaw.insert,z,blankState,
        EdgeDephasing.selectionProjector,Matrix.diagonal_apply,hi,hj,eq_comm]
  have columns : initialized (insert (z.trans B.zero)) B.unitary =
      B.columns * insert z := by
    rw [Port.columns,Matrix.mul_assoc,OwfCommit.NPLocalResponse.insert_comp,initialized]
  simp only [Port.initial,evolve,Port.discard,GateOpening.inputBlank_density,
    channel_apply,density,Matrix.mul_one]
  apply congrArg (OutputChannel.discard d (2^B.env)).apply
  change initialized (insert (z.trans B.zero)) B.unitary *
    (initialized (insert (z.trans B.zero)) B.unitary)ᴴ = _
  rw [columns,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem initial_eq : (port A).initial = initial A ok := by
  have ext {d : ℕ} (a b : State d) (eq : a.density = b.density) : a = b := by
    cases a; cases b; cases eq; rfl
  apply ext
  rw [initial_density,discard_eq A ok]
  rfl

variable (t : Bits s → Bool) (b : Bool) (L : Fin (2^(s+2)) → Bool)

/-- Grouping by any Boolean report commutes with deferral. -/
private theorem grouped {M : Type} [AddCommMonoid M]
    (e : ∀ h, L (record h) = t h) (F : Operator (2^q) → M) (zero : F 0 = 0) :
    (∑ j, F (((port A).test L).kraus b j)) =
      ∑ j, F ((binary A ok t).kraus b j) := by
  refine (sum_paths A ok (fun i K => F (if L i = b then K else 0)) ?_).trans ?_
  · intro i
    simp [zero]
  · simp only [e,binary]

theorem binary_eq (e : ∀ h, L (record h) = t h) :
    readEffect ((port A).test L) b = readEffect (binary A ok t) b :=
  grouped A ok t b L e (fun K => Kᴴ * K) (by simp)

theorem discard_joint (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (port A).discard r).apply ρ =
    (CompiledViews.withReference (discard A ok) r).apply ρ :=
  sum_paths A ok (fun _ K => CircuitDefer.evolve r K ρ)
    (by simp [CircuitDefer.evolve,RewindCircuit.extend])

/-- Summing the immediately measured source histories gives exactly
the channel seen by any external register. -/
theorem discard_measured (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (discard A ok) r).apply ρ =
      ∑ h, CircuitDefer.measured A r ρ h := by
  simp only [CircuitDefer.measured_path]
  exact (basis s).symm.sum_comp (fun h => CircuitDefer.evolve r (path A h) ρ)

theorem binary_joint (e : ∀ h, L (record h) = t h)
    {r : ℕ} (ρ : JointOperator (2^q) r) :
    ((port A).test L).branch b ρ = (binary A ok t).branch b ρ :=
  grouped A ok t b L e (fun K => extendReference _ r K * ρ * (extendReference _ r K)ᴴ) (by simp)

/-- The unnormalized state for a reported bit keeps precisely those
source histories having the requested label. -/
theorem binary_measured {r : ℕ} (ρ : JointOperator (2^q) r) :
    jointToOperator ((binary A ok t).branch b ρ) =
      ∑ h, if t h = b then CircuitDefer.measured A r (jointToOperator ρ) h else 0 := by
  rw [← (basis s).symm.sum_comp]
  ext i j : 1
  simp only [Instrument.branch,binary,jointToOperator,Matrix.submatrix_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases yes : t ((basis s).symm k) = b
  · rw [ite_eq_left yes,ite_eq_left yes]
    have h := CircuitDefer.instrument_branch A ok ((basis s).symm k) ρ
    simp only [CircuitDefer.instrument,Instrument.branch,Finset.univ_unique,
      Finset.sum_singleton,jointToOperator] at h
    exact congrFun (congrFun h i) j
  · simp [yes]

end
end OwfCommit.AdaptiveSender
