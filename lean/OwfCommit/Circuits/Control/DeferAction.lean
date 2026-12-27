import OwfCommit.Circuits.Control.DeferPort

/-!
# Classical reports and retained memory

Deferral does not split or merge the positive-probability outcomes of
the instrument. Consequently even the joint law of a classical report
and the normalized private posterior agrees, in addition to the
subnormalized branch identity with an arbitrary reference.
-/
namespace OwfCommit.CircuitDefer

open Matrix ClassicalInteraction ProverInstruments
open FiniteGateSet (basis)
open CircuitModel (Port Interface)
open SharedOpening (decodeReport)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {q s : ℕ} {C : Type}

/-- Actual adaptive histories, with no scratch outcomes. -/
def action (A : Program q s) (ok : Valid A) (t : Bits s → Option (Message × C)) :
    Action C (2^q) where
  outcomes := 2^s
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => path A ((basis s).symm i)
    complete := by
      simp only [Finset.univ_unique,Finset.sum_singleton]
      exact ((basis s).symm.sum_comp (fun h => (path A h)ᴴ * path A h)).trans (complete A ok) }
  report := fun i => t ((basis s).symm i)

def suffix (i : Fin (2^s)) : Fin (2^(s+2)) := record ((basis s).symm i)

theorem suffix_injective (s : ℕ) : Function.Injective (suffix (s := s)) :=
  (record_injective s).comp (basis s).symm.injective

variable (A : Program q s) (ok : Valid A)
    (labels : Fin (2^(s+2)) → Option (Message × C)) (t : Bits s → Option (Message × C))
    (ρ : State (2^q))

private theorem outcome_branch (i : Fin (2^s)) :
    ((port A).measure labels).branch ρ (suffix i) = (action A ok t).branch ρ i := by
  simp only [Action.branch,Port.measure,MeasuredGateError.action,action,Finset.univ_unique,
    Finset.sum_singleton]
  change operator A (suffix i) * ρ.density * (operator A (suffix i))ᴴ = _
  rw [suffix,operator_record A ok]

theorem outcome_law :
    ((port A).measure labels).outcomeLaw ρ = ((action A ok t).outcomeLaw ρ).map suffix := by
  ext u
  change Fin (2^(s+2)) at u
  by_cases yes : u ∈ Set.range (record (s := s))
  · obtain ⟨h,rfl⟩ := yes
    let i := basis s h
    have eq : record h = suffix i := by simp [suffix,i]
    rw [eq,PMF.map_apply,tsum_eq_single i]
    · simp only [ite_true,Action.outcomeLaw,PMF.ofFintype_apply,Action.weight]
      rw [outcome_branch A ok labels t ρ i]
    · intro k ne
      simp [(suffix_injective s).eq_iff,ne.symm]
  · have impossible (i : Fin (2^s)) : u ≠ suffix i := fun h =>
      yes ⟨(basis s).symm i,h.symm⟩
    have z : ((port A).measure labels).branch ρ u = 0 := by
      simp only [Action.branch,Port.measure,MeasuredGateError.action,Finset.univ_unique,
        Finset.sum_singleton]
      change operator A u * ρ.density * (operator A u)ᴴ = 0
      rw [operator_outside A ok u yes,Matrix.zero_mul,Matrix.zero_mul]
    rw [PMF.map_apply]
    simp [impossible,Action.outcomeLaw,Action.weight,z]

theorem posterior (i : Fin (2^s)) :
    ((port A).measure labels).posterior ρ (suffix i) = (action A ok t).posterior ρ i := by
  have ext {d : ℕ} (a b : State d) (same : a.density = b.density) : a = b := by
    cases a; cases b; cases same; rfl
  apply ext
  simp only [Action.posterior,Action.weight,outcome_branch A ok labels t ρ i]

theorem port_run (agree : ∀ h, labels (record h) = t h) :
    ((port A).measure labels).run ρ = (action A ok t).run ρ := by
  rw [Action.run,Action.run,outcome_law A ok labels t ρ,PMF.map_comp]
  apply congrArg (fun f => ((action A ok t).outcomeLaw ρ).map f)
  funext i
  simp only [Function.comp_apply,posterior A ok labels t ρ i]
  change (labels (record ((basis s).symm i))).map _ = _
  rw [agree]
  rfl

def selected {d r : ℕ} (V : Action C d) (test : Option (Message × C) → Bool)
    (σ : JointOperator d r) : JointOperator d r :=
  ∑ i, if test (V.report i) then V.instrument.branch i σ else 0

theorem port_selected (agree : ∀ h, labels (record h) = t h)
    (test : Option (Message × C) → Bool) {r : ℕ} (σ : JointOperator (2^q) r) :
    selected ((port A).measure labels) test σ = selected (action A ok t) test σ := by
  refine (reported A ok labels test σ).trans ?_
  simp only [agree]
  exact ((basis s).symm.sum_comp
    (fun h => if test (t h) then (instrument A ok).branch h σ else 0)).symm

variable (I : Interface) (n : ℕ) (w : Message) (out : Bits s → Message)

def readLabel (s : ℕ) (i : Fin (2^(s+2))) :=
  decodeReport (I.read n (w ++ List.ofFn ((basis (s+2)).symm i)))

theorem act_measure (load : I.load n (2^q) w = some (port A)) :
    I.act n (2^q) w = (port A).measure (readLabel I n w s) := by
  rw [Interface.act,Interface.select,load]
  rfl

/-- Exact replacement in a classical interaction, including the state
passed to the next call on every successful report. -/
theorem act_run (load : I.load n (2^q) w = some (port A))
    (read : ∀ h, I.read n (w ++ List.ofFn h ++ [false,false]) = out h) :
    (I.act n (2^q) w).run ρ = (action A ok (decodeReport ∘ out)).run ρ := by
  rw [act_measure A I n w load]
  apply port_run
  intro h
  rw [readLabel,record_bits,← List.append_assoc,read]
  rfl

theorem act_selected (load : I.load n (2^q) w = some (port A))
    (read : ∀ h, I.read n (w ++ List.ofFn h ++ [false,false]) = out h)
    (test : Option (Message × Message) → Bool) {r : ℕ} (σ : JointOperator (2^q) r) :
    selected (I.act n (2^q) w) test σ =
      selected (action A ok (decodeReport ∘ out)) test σ := by
  rw [act_measure A I n w load]
  apply port_selected
  intro h
  rw [readLabel,record_bits,← List.append_assoc,read]
  rfl

end
end OwfCommit.CircuitDefer
