import OwfCommit.Circuits.Ancillas.Continuation
import OwfCommit.Circuits.Adaptive.SenderPorts

/-!
# Initialization, preparation and readout with fresh sender qubits

Each source Kraus operator fixes the initial work column to zero and
selects a final work row of an adaptive path. The binary test can read
both the work outcome and the classical history. The compiled port has
two further scratch bits. All indices outside the embedded source
outcomes contribute zero, independently of their readout labels.
-/
namespace OwfCommit.CircuitFreshSender
open Matrix ClassicalInteraction ProverInstruments
open CircuitDefer (Program Valid record)
open FreshAncilla (bits results slice complete_results port operator suffix
  operator_record operator_outside address address_injective)
open AdaptiveSender (initial_density)
open SharedOpening (blankState)
open InverterGateError (evolve)
open NativeSenderOpening (readEffect)
open OutputChannel (Channel)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 630000
set_option maxRecDepth 2800

variable {q w s : ℕ} (A : Program (q+w) s) (ok : Valid A)

/-- Keep the data register and forget both measured outcomes. -/
def discard : Channel (2^q) (2^q) where
  rank := 2^w * 2^s
  kraus i := slice A (results w s i).1 (results w s i).2
  complete := complete_results A ok

def initial : State (2^q) := evolve (discard A ok) (blankState 0)

/-- The two branches sum disjoint sets of source outcomes. -/
def binary (t : Bits (w+s) → Bool) : Instrument Bool (2^q) where
  rank _ := 2^w * 2^s
  kraus b i := if t (bits (results w s i).1 (results w s i).2) = b then
    slice A (results w s i).1 (results w s i).2 else 0
  complete := by
    rw [Fintype.sum_bool,← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl ?_).trans (discard A ok).complete
    intro i _
    cases t (bits (results w s i).1 (results w s i).2) <;> simp [discard]

include ok in
/-- Restrict the physical sum to the addresses of actual work and
history outcomes, for any summand vanishing on zero Kraus operators. -/
theorem sum_slices {M : Type} [AddCommMonoid M]
    (F : Fin (2^(w+s+2)) → Operator (2^q) → M) (zero : ∀ i, F i 0 = 0) :
    (∑ j, F j (operator A j)) =
      ∑ i : Fin (2^w * 2^s), F (record (bits (results w s i).1 (results w s i).2))
        (slice A (results w s i).1 (results w s i).2) := by
  let f (j : Fin (2^(w+s+2))) := F j (operator A j)
  have restrict : (∑ j, f j) = ∑ j ∈ Finset.univ.image (address w s), f j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ miss
    have bad : ∀ u h, j ≠ suffix u h := by
      intro u h eq
      refine miss (Finset.mem_image.mpr ⟨(results w s).symm (u,h),Finset.mem_univ _,?_⟩)
      rw [address,Equiv.apply_symm_apply,eq]
    change F j (operator A j) = 0
    rw [operator_outside A ok j bad,zero]
  rw [restrict,Finset.sum_image (address_injective w s).injOn]
  simp only [f,address,operator_record A ok]
  rfl

theorem discard_eq (ρ : Operator (2^q)) :
    (port A).discard.apply ρ = (discard A ok).apply ρ :=
  sum_slices A ok (fun _ K => K * ρ * Kᴴ) (by simp)

theorem pullback_eq (T : Operator (2^q)) :
    (port A).discard.pullback T = (discard A ok).pullback T :=
  sum_slices A ok (fun _ K => Kᴴ * T * K) (by simp)

theorem initial_eq : (port A).initial = initial A ok := by
  have ext {d : ℕ} (a b : State d) (eq : a.density = b.density) : a = b := by
    cases a
    cases b
    cases eq
    rfl
  apply ext
  rw [initial_density,discard_eq A ok]
  rfl

theorem discard_joint (r : ℕ) (ρ : Operator (2^q*r)) :
    (CompiledViews.withReference (port A).discard r).apply ρ =
      (CompiledViews.withReference (discard A ok) r).apply ρ :=
  sum_slices A ok (fun _ K => CircuitDefer.evolve r K ρ)
    (by simp [CircuitDefer.evolve,RewindCircuit.extend])

variable (t : Bits (w+s) → Bool) (b : Bool) (L : Fin (2^(w+s+2)) → Bool)

private theorem grouped {M : Type} [AddCommMonoid M]
    (e : ∀ h, L (record h) = t h) (F : Operator (2^q) → M) (zero : F 0 = 0) :
    (∑ j, F (((port A).test L).kraus b j)) = ∑ j, F ((binary A ok t).kraus b j) := by
  refine (sum_slices A ok (fun i K => F (if L i = b then K else 0)) ?_).trans ?_
  · intro i
    simp [zero]
  · simp only [e,binary]

theorem binary_eq (e : ∀ h, L (record h) = t h) :
    readEffect ((port A).test L) b = readEffect (binary A ok t) b :=
  grouped A ok t b L e (fun K => Kᴴ * K) (by simp)

theorem binary_joint (e : ∀ h, L (record h) = t h)
    {r : ℕ} (ρ : JointOperator (2^q) r) :
    ((port A).test L).branch b ρ = (binary A ok t).branch b ρ :=
  grouped A ok t b L e (fun K => extendReference _ r K * ρ * (extendReference _ r K)ᴴ) (by simp)

end
end OwfCommit.CircuitFreshSender
