import OwfCommit.OneWayness.UniformInverter

/-! Read a prefix of a measured candidate without changing the circuit, flag, or fair suffixes. The public security parameter and the number of returned bits are separate. -/
namespace OwfCommit.LengthPreservingHashRead

open FairTapeMachine (Code)
open UniformInverter (QuantumCode backend Readout Mode born blockWord runBlock)
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {n m q : ℕ}

def initial (h : n ≤ m) (v : Bits m) : Bits n := fun i => v (Fin.castLE h i)

theorem shorter (R : Readout) (h : n ≤ m) (fits : R.Fits m q) : R.Fits n q := by
  unfold Readout.Fits at *
  omega

theorem read (R : Readout) (h : n ≤ m) (fits : R.Fits m q) (j : Fin (2^q)) :
    R.read n q j = (R.read m q j).map (initial h) := by
  obtain ⟨v,rfl⟩ := (FiniteGateSet.basis q).surjective j
  rw [R.read_basis (shorter _ h fits),R.read_basis fits]
  cases v ⟨R.flag,fits.1⟩ <;> rfl

def Compatible (h : n ≤ m) (p : Option (Bits m) → Bool) (s : Option (Bits n) → Bool) :=
  p none = false ∧ ∀ x, p (some x) = true → s (some (initial h x)) = true

variable {p : Option (Bits m) → Bool} {s : Option (Bits n) → Bool}

theorem event {α : Type} [Fintype α] (μ : PMF α) (P S : α → Bool)
    (ok : ∀ x, P x = true → S x = true) : (μ.map P) true ≤ (μ.map S) true := by
  rw [PMF.map_apply,PMF.map_apply,tsum_fintype,tsum_fintype]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : P x = true
  · simp [h,ok x h]
  · simp [h]

theorem block_le (h : n ≤ m) (ok : Compatible h p s) (mode : Mode) (R : Readout)
    (b : GateStream.Block) :
    ((runBlock mode R m b).map p) true ≤ ((runBlock mode R n b).map s) true := by
  by_cases fits : R.Fits m b.qubits
  · rw [runBlock,ite_eq_left fits,runBlock,ite_eq_left (shorter _ h fits),PMF.map_comp,PMF.map_comp]
    apply event
    intro j
    simp only [Function.comp_apply,read R h fits]
    cases R.read m b.qubits j with
    | none => simp [ok.1]
    | some x => exact ok.2 x
  · rw [runBlock,ite_eq_right fits,PMF.pure_map,ok.1]
    simp

variable {d : ℕ → ℕ}

def point (Q : QuantumCode d) (n m : ℕ) (v : Bits (d n)) : PMF (Option (Bits m)) :=
  match Q.parsed n v with
  | none => PMF.pure none
  | some b => runBlock Q.mode Q.layout m b

def observe : {d : ℕ → ℕ} → Code backend d → (n m : ℕ) → Bits (d n) → PMF (Option (Bits m))
  | _, .call Q, n, m, v => point Q n m v
  | _, .fair _ _ _ P, n, m, v =>
      (PMF.uniformOfFintype _).bind fun t => observe P n m (FairTapeMachine.append v t)

theorem same (P : Code backend d) (n : ℕ) (v : Bits (d n)) : observe P n n v = P.run n v := by
  induction P with
  | call Q => rfl
  | fair _ _ W P ih =>
    rw [observe,Code.run_fair]
    exact congrArg (PMF.bind _) (funext fun t => ih _)

theorem reduce (P : Code backend d) (v : Bits (d n)) (h : n ≤ m) (ok : Compatible h p s) :
    ((observe P n m v).map p) true ≤ ((P.run n v).map s) true := by
  rw [← same]
  induction P with
  | call Q =>
    rw [observe,observe,point,point]
    cases (show QuantumCode _ from Q).parsed n v with
    | none => simp [PMF.pure_map,ok.1]
    | some b => exact block_le h ok _ _ b
  | fair _ _ W P ih =>
    rw [observe,observe,PMF.map_bind,PMF.map_bind,PMF.bind_apply,PMF.bind_apply,
      tsum_fintype,tsum_fintype]
    exact Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (ih _) zero_le)

end

end OwfCommit.LengthPreservingHashRead
