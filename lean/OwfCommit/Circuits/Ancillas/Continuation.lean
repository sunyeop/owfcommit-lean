import OwfCommit.Circuits.Ancillas.Action
import OwfCommit.Circuits.Ancillas.Port

/-!
# Continuations after a call with measured work qubits

The output register of the compiled port consists of the measured work
qubits, the history, and two clean scratch bits. Each original outcome
is matched at its own record. Extra records contribute the zero operator,
also in the presence of an arbitrary reference and subsequent observer.
-/
namespace OwfCommit.FreshAncilla

open ClassicalInteraction Matrix
open CircuitModel (Interface Port)
open CircuitContinuation (Report Equivalent follow)
open CircuitDefer (Program Valid record_injective record_bits readLabel)
open SharedOpening (decodeReport)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 2800

def address (w s : ℕ) (i : Fin (2^w * 2^s)) : Fin (2^(w+s+2)) :=
  suffix (results w s i).1 (results w s i).2

theorem address_injective (w s : ℕ) : Function.Injective (address w s) := by
  intro i j eq
  have e := record_injective (w+s) eq
  change Fin.append ((basis w).symm (results w s i).1) (results w s i).2 =
    Fin.append ((basis w).symm (results w s j).1) (results w s j).2 at e
  apply (results w s).injective
  apply Prod.ext
  · apply (basis w).symm.injective
    funext a
    simpa only [Fin.append_left] using congrFun e (Fin.castAdd s a)
  · funext a
    simpa only [Fin.append_right] using congrFun e (Fin.natAdd w a)

variable {q w s r : ℕ} (A : Program (q+w) s) (ok : Valid A)

theorem port_branch (t : Bits (w+s) → Report) (label : Fin (2^(w+s+2)) → Report)
    (i : Fin (2^w * 2^s)) (ρ : JointOperator (2^q) r) :
    ((port A).measure label).instrument.branch (address w s i) ρ =
      (action A ok t).instrument.branch i ρ := by
  rw [Port.measured_branch]
  change extendReference _ _ (operator A (address w s i)) * ρ *
    (extendReference _ _ (operator A (address w s i)))ᴴ = _
  rw [address,operator_record A ok]
  simp only [action,Instrument.branch,Finset.univ_unique,Finset.sum_singleton]

include ok in
theorem port_zero (label : Fin (2^(w+s+2)) → Report) (i : Fin (2^(w+s+2)))
    (bad : ∀ u h, i ≠ suffix u h) (ρ : JointOperator (2^q) r) :
    ((port A).measure label).instrument.branch i ρ = 0 := by
  rw [Port.measured_branch]
  change extendReference _ _ (operator A i) * ρ * (extendReference _ _ (operator A i))ᴴ = _
  rw [operator_outside A ok i bad]
  simp

theorem deferred_labels (t : Bits (w+s) → Report) (label : Fin (2^(w+s+2)) → Report)
    (agree : ∀ u h, label (suffix u h) = t (bits u h)) :
    Equivalent (action A ok t) ((port A).measure label) := by
  intro r K z ρ
  let f (i : Fin (2^(w+s+2))) :=
    K (label i) (((port A).measure label).instrument.branch i ρ)
  have restrict : (∑ i, f i) = ∑ i ∈ Finset.univ.image (address w s), f i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ miss
    have bad : ∀ u h, i ≠ suffix u h := by
      intro u h e
      refine miss (Finset.mem_image.mpr ⟨(results w s).symm (u,h),Finset.mem_univ _,?_⟩)
      rw [address,Equiv.apply_symm_apply,e]
    unfold f
    rw [port_zero A ok label i bad,z]
  change follow (action A ok t) K ρ = ∑ i, f i
  rw [restrict,Finset.sum_image (address_injective w s).injOn]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [port_branch A ok t label i ρ,address,agree]
  rfl

theorem act_measure (I : Interface) (n : ℕ) (z : Message)
    (load : I.load n (2^q) z = some (port A)) :
    I.act n (2^q) z = (port A).measure (readLabel I n z (w+s)) := by
  rw [Interface.act,Interface.select,load]
  rfl

theorem deferred (I : Interface) (n : ℕ) (z : Message)
    (out : Bits (w+s) → Message) (load : I.load n (2^q) z = some (port A))
    (read : ∀ h : Bits (w+s), I.read n (z ++ List.ofFn h ++ [false,false]) = out h) :
    Equivalent (action A ok (decodeReport ∘ out)) (I.act n (2^q) z) := by
  rw [act_measure A I n z load]
  apply deferred_labels
  intro u h
  rw [readLabel,suffix,record_bits,← List.append_assoc,read]
  rfl

end
end OwfCommit.FreshAncilla
