import OwfCommit.Circuits.Ancillas.SenderMeasured
import OwfCommit.Circuits.Ancillas.ZeroBase

/-!
# Recovery of the original sender when the work width is zero

The single work value contributes no bit to the observer input.
Reindexing by the original history preserves each individual Kraus
operator, the two preparation channels and the binary instrument.
-/
namespace OwfCommit.CircuitFreshSender
open ClassicalInteraction Matrix ProverInstruments
open CircuitDefer (Program Valid)
open FreshAncilla (zeroHistory zeroHistory_bits zeroOutcome zero_slice)
open SharedOpening (blankState)
open NativeSenderOpening (readEffect)
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

variable {q s r : ℕ} (A : Program q s) (ok : Valid A)

theorem zero_measured (r : ℕ) (ρ : Operator (2^q*r)) (h : Bits s) (u : Fin (2^0)) :
    measured (q := q) (w := 0) A r ρ h u = CircuitDefer.measured A r ρ h := by
  rw [measured_slice,zero_slice,CircuitDefer.measured_path]

theorem zero_discard_kraus (i : Fin (2^s)) :
    (discard (q := q) (w := 0) A ok).kraus (zeroOutcome s i) =
      (AdaptiveSender.discard A ok).kraus i := by
  simp only [discard,AdaptiveSender.discard,zeroOutcome,Equiv.coe_fn_mk,
    Equiv.apply_symm_apply,zero_slice]

private theorem discard_sum {M : Type} [AddCommMonoid M] (f : Operator (2^q) → M) :
    (∑ i, f ((discard (q := q) (w := 0) A ok).kraus i)) =
      ∑ i, f ((AdaptiveSender.discard A ok).kraus i) := by
  let F := fun i : Fin (2^0 * 2^s) => f ((discard (q := q) (w := 0) A ok).kraus i)
  refine ((zeroOutcome s).sum_comp F).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg f (zero_discard_kraus A ok i)

theorem zero_discard (ρ : Operator (2^q)) :
    (discard (q := q) (w := 0) A ok).apply ρ =
      (AdaptiveSender.discard A ok).apply ρ :=
  discard_sum A ok (fun K => K * ρ * Kᴴ)

theorem zero_pullback (T : Operator (2^q)) :
    (discard (q := q) (w := 0) A ok).pullback T =
      (AdaptiveSender.discard A ok).pullback T :=
  discard_sum A ok (fun K => Kᴴ * T * K)

theorem zero_discard_joint (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (discard (q := q) (w := 0) A ok) r).apply ρ =
      (CompiledViews.withReference (AdaptiveSender.discard A ok) r).apply ρ :=
  discard_sum A ok (fun K => CircuitDefer.evolve r K ρ)

theorem zero_initial :
    initial (q := q) (w := 0) A ok = AdaptiveSender.initial A ok := by
  have ext : Function.Injective (@State.density (2^q)) := by
    rintro ⟨ρ,hρ,nρ⟩ ⟨σ,hσ,nσ⟩ eq
    change ρ = σ at eq
    subst σ
    rfl
  exact ext (zero_discard A ok (blankState 0).density)

variable (t : Bits s → Bool) (b : Bool)

theorem zero_binary_kraus (i : Fin (2^s)) :
    (binary (q := q) (w := 0) A ok (t ∘ zeroHistory)).kraus b (zeroOutcome s i) =
      (AdaptiveSender.binary A ok t).kraus b i := by
  simp only [binary,AdaptiveSender.binary,zeroOutcome,Equiv.coe_fn_mk,
    Equiv.apply_symm_apply,zero_slice,Function.comp_apply,zeroHistory_bits]

private theorem binary_sum {M : Type} [AddCommMonoid M] (f : Operator (2^q) → M) :
    (∑ i, f ((binary (q := q) (w := 0) A ok (t ∘ zeroHistory)).kraus b i)) =
      ∑ i, f ((AdaptiveSender.binary A ok t).kraus b i) := by
  let F := fun i : Fin (2^0 * 2^s) =>
    f ((binary (q := q) (w := 0) A ok (t ∘ zeroHistory)).kraus b i)
  refine ((zeroOutcome s).sum_comp F).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg f (zero_binary_kraus A ok t b i)

theorem zero_binary :
    readEffect (binary (q := q) (w := 0) A ok (t ∘ zeroHistory)) b =
      readEffect (AdaptiveSender.binary A ok t) b :=
  binary_sum A ok t b (fun K => Kᴴ * K)

theorem zero_binary_joint (ρ : JointOperator (2^q) r) :
    (binary (q := q) (w := 0) A ok (t ∘ zeroHistory)).branch b ρ =
      (AdaptiveSender.binary A ok t).branch b ρ :=
  binary_sum A ok t b (fun K => extendReference _ r K * ρ * (extendReference _ r K)ᴴ)

end
end OwfCommit.CircuitFreshSender
