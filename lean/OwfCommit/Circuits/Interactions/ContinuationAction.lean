import OwfCommit.Circuits.Control.Defer
import OwfCommit.Circuits.GateLists.AlphabetReply

/-!
# Substitution of adaptive circuits under continuations

A continuation sees the classical report and the subnormalized joint
operator of that branch. It may be chosen separately at each report.
It must send zero to zero, so that a compiler can introduce extra
measurement outcomes of weight zero. No bijection between the outcome
types, nor any bound on the reference register, is required.
-/

namespace OwfCommit.CircuitContinuation

open ClassicalInteraction ProverInstruments
open CircuitModel (Interface Port)
open CircuitDefer (Program Valid action port record record_injective
  port_branch port_zero readLabel record_bits act_measure)
open SharedOpening (decodeReport)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 2300

abbrev Report := Option (Message × Message)
abbrev After (d r : ℕ) := Report → JointOperator d r → JointOperator d r

variable {d r : ℕ}

def follow (A : Action Message d) (K : After d r) (ρ : JointOperator d r) :=
  ∑ i, K (A.report i) (A.instrument.branch i ρ)

def Equivalent (A B : Action Message d) : Prop :=
  ∀ {r : ℕ} (K : After d r), (∀ a, K a 0 = 0) → ∀ ρ, follow A K ρ = follow B K ρ

namespace Equivalent

variable {A B C : Action Message d}

@[refl] theorem refl (A : Action Message d) : Equivalent A A := fun _ _ _ => rfl

theorem of_eq (h : A = B) : Equivalent A B := h ▸ refl A

@[symm] theorem symm (h : Equivalent A B) : Equivalent B A :=
  fun K z ρ => (h K z ρ).symm

theorem trans (h : Equivalent A B) (g : Equivalent B C) : Equivalent A C :=
  fun K z ρ => (h K z ρ).trans (g K z ρ)

theorem selected (h : Equivalent A B) (f : Report → Bool) (ρ : JointOperator d r) :
    CircuitDefer.selected A f ρ = CircuitDefer.selected B f ρ :=
  h (fun a σ => if f a then σ else 0) (fun _ => by simp) ρ

end Equivalent

def idle (d : ℕ) : Action Message d := (Port.idle d).measure (fun _ => none)

theorem idle_eq (I : Interface) (n d : ℕ) (w : Message) (bad : I.load n d w = none) :
    I.act n d w = idle d := by
  rw [Interface.act,Interface.select,bad]
  rfl

theorem disabled (I : Interface) (n d : ℕ) (w : Message) (bad : I.load n d w = none) :
    Equivalent (idle d) (I.act n d w) :=
  Equivalent.of_eq (idle_eq I n d w bad).symm

variable {q s : ℕ}

/-- Retain the individual history records when applying the next
operation. The unused scratch outcomes vanish before the sum is taken. -/
theorem deferred_labels (A : Program q s) (ok : Valid A)
    (t : Bits s → Report) (labels : Fin (2^(s+2)) → Report)
    (agree : ∀ h, labels (record h) = t h) :
    Equivalent (action A ok t) ((port A).measure labels) := by
  intro r K z ρ
  let f (u : Fin (2^(s+2))) := K (labels u)
    (((port A).measure labels).instrument.branch u ρ)
  have restrict : (∑ u, f u) = ∑ u ∈ Finset.univ.image (record (s := s)), f u := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro u _ miss
    have bad : u ∉ Set.range record := by
      rintro ⟨h,rfl⟩
      exact miss (Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩)
    unfold f
    rw [port_zero A ok labels u bad,z]
  change follow (action A ok t) K ρ = ∑ u, f u
  rw [restrict,Finset.sum_image (record_injective s).injOn]
  simp only [f,port_branch A ok,agree]
  exact (basis s).symm.sum_comp
    (fun h => K (t h) ((CircuitDefer.instrument A ok).branch h ρ))

theorem deferred (A : Program q s) (ok : Valid A) (I : Interface) (n : ℕ) (w : Message)
    (out : Bits s → Message) (load : I.load n (2^q) w = some (port A))
    (read : ∀ h, I.read n (w ++ List.ofFn h ++ [false,false]) = out h) :
    Equivalent (action A ok (decodeReport ∘ out)) (I.act n (2^q) w) := by
  rw [act_measure A I n w load]
  apply deferred_labels
  intro h
  rw [readLabel,record_bits,← List.append_assoc,read]
  rfl

end
end OwfCommit.CircuitContinuation
