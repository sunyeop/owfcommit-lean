import OwfCommit.Circuits.Ancillas.Continuation

/-!
# Outcome laws for adaptive calls with measured work registers

An outcome names the work row and the complete adaptive history.
The port embeds these two fields into an output with two additional
clean bits. Positive outcomes, their classical reports, and the retained
normalized state all correspond under the same embedding.
-/
namespace OwfCommit.FreshAncilla

open Matrix ClassicalInteraction ProverInstruments
open CircuitContinuation (Report)
open CircuitDefer (Program Valid record record_bits readLabel selected)
open FiniteGateSet (basis)
open CircuitModel (Port Interface)
open SharedOpening (decodeReport)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 2400

variable {q w s : ℕ}

def splitHistory (w s : ℕ) : Bits (w+s) ≃ Fin (2^w) × Bits s :=
  (TwoPhaseCommitment.splitTape w s).trans (Equiv.prodCongr (basis w) (Equiv.refl _))

theorem split_bits (u : Fin (2^w)) (h : Bits s) :
    splitHistory w s (bits u h) = (u,h) := by
  have e : TwoPhaseCommitment.splitTape w s (bits u h) = ((basis w).symm u,h) := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left ((basis w).symm u) h i
    · exact Fin.append_right ((basis w).symm u) h i
  rw [splitHistory,Equiv.trans_apply,e]
  exact Prod.ext ((basis w).apply_symm_apply u) rfl

theorem bits_split (h : Bits (w+s)) :
    bits (splitHistory w s h).1 (splitHistory w s h).2 = h := by
  apply (splitHistory w s).injective
  rw [split_bits]

def histories (w s : ℕ) : Fin (2^w * 2^s) ≃ Bits (w+s) :=
  (results w s).trans (splitHistory w s).symm

theorem histories_apply (i : Fin (2^w * 2^s)) :
    histories w s i = bits (results w s i).1 (results w s i).2 := by
  apply (splitHistory w s).injective
  rw [histories,Equiv.trans_apply,Equiv.apply_symm_apply,split_bits]

theorem address_history (i : Fin (2^w * 2^s)) :
    address w s i = record (histories w s i) := by
  rw [histories_apply]
  rfl

theorem address_symm (h : Bits (w+s)) :
    address w s ((histories w s).symm h) = record h := by
  rw [address_history,Equiv.apply_symm_apply]

variable (A : Program (q+w) s) (ok : Valid A)
    (labels : Fin (2^(w+s+2)) → Report) (t : Bits (w+s) → Report)
    (ρ : State (2^q))

theorem report_history (i : Fin (2^w * 2^s)) :
    (action A ok t).report i = t (histories w s i) := by
  rw [histories_apply]
  rfl

theorem outcome_branch (i : Fin (2^w * 2^s)) :
    ((port A).measure labels).branch ρ (address w s i) = (action A ok t).branch ρ i := by
  simp only [Action.branch,Port.measure,MeasuredGateError.action,action,Finset.univ_unique,
    Finset.sum_singleton]
  change operator A (address w s i) * ρ.density * (operator A (address w s i))ᴴ = _
  rw [address,operator_record A ok]

include ok in
theorem outside_branch (u : Fin (2^(w+s+2))) (bad : u ∉ Set.range (address w s)) :
    ((port A).measure labels).branch ρ u = 0 := by
  have avoid : ∀ v h, u ≠ suffix v h := by
    intro v h e
    apply bad
    refine ⟨(results w s).symm (v,h),?_⟩
    rw [address,Equiv.apply_symm_apply,e]
  simp only [Action.branch,Port.measure,MeasuredGateError.action,Finset.univ_unique,
    Finset.sum_singleton]
  change operator A u * ρ.density * (operator A u)ᴴ = 0
  rw [operator_outside A ok u avoid,Matrix.zero_mul,Matrix.zero_mul]

theorem outcome_mass (i : Fin (2^w * 2^s)) :
    ((port A).measure labels).outcomeLaw ρ (address w s i) = (action A ok t).outcomeLaw ρ i := by
  simp only [Action.outcomeLaw,PMF.ofFintype_apply,Action.weight,outcome_branch A ok labels t ρ i]

theorem outcome_law :
    ((port A).measure labels).outcomeLaw ρ = ((action A ok t).outcomeLaw ρ).map (address w s) := by
  ext u
  change Fin (2^(w+s+2)) at u
  by_cases yes : u ∈ Set.range (address w s)
  · obtain ⟨i,rfl⟩ := yes
    rw [PMF.map_apply,tsum_eq_single i]
    · simp only [ite_true,Action.outcomeLaw,PMF.ofFintype_apply,Action.weight]
      rw [outcome_branch A ok labels t ρ i]
    · intro k ne
      simp [(address_injective w s).eq_iff,ne.symm]
  · have impossible (i : Fin (2^w * 2^s)) : u ≠ address w s i :=
      fun h => yes ⟨i,h.symm⟩
    rw [PMF.map_apply]
    simp [impossible,Action.outcomeLaw,Action.weight,outside_branch A ok labels ρ u yes]

theorem outcome_support (i : Fin (2^w * 2^s)) :
    address w s i ∈ (((port A).measure labels).outcomeLaw ρ).support ↔
      i ∈ ((action A ok t).outcomeLaw ρ).support := by
  change ((port A).measure labels).outcomeLaw ρ (address w s i) ≠ 0 ↔
    (action A ok t).outcomeLaw ρ i ≠ 0
  rw [outcome_mass A ok labels t ρ i]

theorem outcome_support_iff (u : Fin (2^(w+s+2))) :
    u ∈ (((port A).measure labels).outcomeLaw ρ).support ↔
      ∃ i ∈ ((action A ok t).outcomeLaw ρ).support, address w s i = u := by
  rw [outcome_law A ok labels t ρ,PMF.mem_support_map_iff]
  constructor <;> rintro ⟨i,p,e⟩ <;> exact ⟨i,p,e⟩

theorem posterior (i : Fin (2^w * 2^s)) :
    ((port A).measure labels).posterior ρ (address w s i) = (action A ok t).posterior ρ i := by
  have ext {d : ℕ} (a b : State d) (same : a.density = b.density) : a = b := by
    cases a
    cases b
    cases same
    rfl
  apply ext
  simp only [Action.posterior,Action.weight,outcome_branch A ok labels t ρ i]

theorem port_run (agree : ∀ h, labels (record h) = t h) :
    ((port A).measure labels).run ρ = (action A ok t).run ρ := by
  rw [Action.run,Action.run,outcome_law A ok labels t ρ,PMF.map_comp]
  apply congrArg (fun f => ((action A ok t).outcomeLaw ρ).map f)
  funext i
  simp only [Function.comp_apply,posterior A ok labels t ρ i]
  change (labels (address w s i)).map _ = _
  rw [address_history,agree,histories_apply]
  rfl

theorem port_selected (agree : ∀ h, labels (record h) = t h)
    (test : Report → Bool) {r : ℕ} (σ : JointOperator (2^q) r) :
    selected ((port A).measure labels) test σ = selected (action A ok t) test σ :=
  (CircuitContinuation.Equivalent.selected
    (deferred_labels A ok t labels (fun u h => agree (bits u h))) test σ).symm

variable (I : Interface) (n : ℕ) (z : Message) (out : Bits (w+s) → Message)

theorem act_run (load : I.load n (2^q) z = some (port A))
    (read : ∀ h, I.read n (z ++ List.ofFn h ++ [false,false]) = out h) :
    (I.act n (2^q) z).run ρ = (action A ok (decodeReport ∘ out)).run ρ := by
  rw [act_measure A I n z load]
  apply port_run
  intro h
  rw [readLabel,record_bits,← List.append_assoc,read]
  rfl

theorem act_selected (load : I.load n (2^q) z = some (port A))
    (read : ∀ h, I.read n (z ++ List.ofFn h ++ [false,false]) = out h)
    (test : Report → Bool) {r : ℕ} (σ : JointOperator (2^q) r) :
    selected (I.act n (2^q) z) test σ =
      selected (action A ok (decodeReport ∘ out)) test σ :=
  (CircuitContinuation.Equivalent.selected
    (deferred A ok I n z out load read) test σ).symm

end
end OwfCommit.FreshAncilla
