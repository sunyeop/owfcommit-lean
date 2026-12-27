import OwfCommit.Arguments.Soundness.SequentialSoundness

/-! Execution of successive rounds with persistent prover memory. A failed
round is absorbing. Each prefix experiment is a marginal of this execution. -/

namespace OwfCommit.PrefixExecution

open SequentialSoundness
open scoped ENNReal
noncomputable section

structure Process (σ : Type*) where
  initial : PMF σ
  step : ℕ → σ → PMF (Option σ)

namespace Process

variable {σ : Type*} (F : Process σ)

def advance (j : ℕ) : Option σ → PMF (Option σ)
  | none => PMF.pure none
  | some s => F.step j s

def run : ℕ → PMF (Option σ)
  | 0 => F.initial.map some
  | j+1 => (run j).bind (F.advance j)

def accepted (k : ℕ) : PMF Bool := (F.run k).map Option.isSome

def trial (j : ℕ) : PMF (Bool × Bool) :=
  (F.run j).bind fun prior =>
    (F.advance j prior).map (fun next => (prior.isSome, next.isSome))

theorem trial_before (j : ℕ) : (F.trial j).map Prod.fst = F.accepted j := by
  simp only [trial, accepted, PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp only [show ∀ (p : PMF (Option σ)) (b : Bool), p.map (fun _ => b) = PMF.pure b
    from fun p b => PMF.map_const p b]
  rfl

theorem trial_after (j : ℕ) :
    (F.trial j).map (fun r => r.1 && r.2) = F.accepted (j+1) := by
  simp only [trial, accepted, run, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext prior
  cases prior <;> simp [advance, PMF.pure_map]

theorem accepted_zero : F.accepted 0 = PMF.pure true := by
  exact (PMF.map_comp some F.initial Option.isSome).trans (PMF.map_const F.initial true)

private theorem both_true (μ : PMF (Bool × Bool)) :
    μ.map (fun r => r.1 && r.2) true = μ (true,true) := by
  rw [PMF.map_apply, tsum_eq_single (true,true)]
  · simp
  · rintro ⟨a,b⟩ hab
    cases a <;> cases b <;> simp_all

def prefixExperiment : PrefixExperiment where
  trial := F.trial
  prefix_zero := by rw [F.trial_before, F.accepted_zero, PMF.pure_apply_self]
  prefix_succ j := by rw [F.trial_before, ← F.trial_after, both_true]

/-- The selected real round receives the live state of the successful prefix.
    A failed prefix uses the half-success fallback and makes no further call
    to the prover. -/
def selected : ℕ → PMF Bool
  | 0 => PMF.uniformOfFintype Bool
  | j+1 => (PMF.uniformOfFintype Bool).bind fun head => if head then
      (F.run j).bind (fun
        | none => PMF.uniformOfFintype Bool
        | some s => (F.step j s).map Option.isSome)
    else selected j

theorem selected_eq (k : ℕ) : F.selected k = F.prefixExperiment.selectedExperiment k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    unfold selected PrefixExperiment.selectedExperiment
    congr 1
    funext head
    cases head
    · exact ih
    · change _ = (F.trial j).bind _
      simp only [trial, PMF.bind_bind, PMF.bind_map, ite_true]
      congr 1
      funext prior
      cases prior with
      | none => simp [advance]; rfl
      | some s => rfl

/-- Fix the *external* challenge. Live states answer it using the actual
    one-round response. The half-success fallback only answers challenge 0. -/
def selectedAgainst (answer : ℕ → σ → Bool → PMF Bool) (b : Bool) : ℕ → PMF Bool
  | 0 => PMF.pure (!b)
  | j+1 => (PMF.uniformOfFintype Bool).bind fun head => if head then
      (F.run j).bind (fun
        | none => PMF.pure (!b)
        | some s => answer j s b)
    else selectedAgainst answer b j

private theorem uniform_not :
    (PMF.uniformOfFintype Bool).bind (fun b => PMF.pure (!b)) = PMF.uniformOfFintype Bool := by
  ext y
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases y <;> simp [PMF.pure_apply]

theorem average_selectedAgainst (answer : ℕ → σ → Bool → PMF Bool)
    (h : ∀ j s, (PMF.uniformOfFintype Bool).bind (answer j s) = (F.step j s).map Option.isSome)
    (k : ℕ) : (PMF.uniformOfFintype Bool).bind (fun b => F.selectedAgainst answer b k) =
      F.selected k := by
  induction k with
  | zero => exact uniform_not
  | succ j ih =>
    simp only [selectedAgainst,selected]
    rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (PMF.uniformOfFintype Bool)]
    congr 1
    funext head
    cases head
    · exact ih
    · simp only [ite_true]
      rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (F.run j)]
      congr 1
      funext prior
      cases prior with
      | none => exact uniform_not
      | some s => exact h j s

end Process

/-- The index may contain the generated graph together with its correlated
    initial state. Sample it once for a whole trial. -/
def mixedPrefix {ι : Type*} {σ : ι → Type*} (μ : PMF ι) (F : (i : ι) → Process (σ i)) :
    PrefixExperiment where
  trial j := μ.bind fun i => (F i).trial j
  prefix_zero := by
    simp only [PMF.map_bind, Process.trial_before, Process.accepted_zero,
      PMF.bind_const, PMF.pure_apply_self]
  prefix_succ j := by
    simp only [PMF.map_bind, PMF.bind_apply]
    exact tsum_congr fun i => congrArg (μ i * ·) ((F i).prefixExperiment.prefix_succ j)

theorem mixed_after {ι : Type*} {σ : ι → Type*} (μ : PMF ι) (F : (i : ι) → Process (σ i))
    (j : ℕ) : ((mixedPrefix μ F).trial j).map (fun r => r.1 && r.2) =
      μ.bind fun i => (F i).accepted (j+1) := by
  simp only [mixedPrefix, PMF.map_bind, Process.trial_after]

theorem mixed_selected {ι : Type*} {σ : ι → Type*} (μ : PMF ι) (F : (i : ι) → Process (σ i))
    (k : ℕ) : (mixedPrefix μ F).selectedExperiment k = μ.bind fun i => (F i).selected k := by
  induction k with
  | zero => exact (PMF.bind_const _ _).symm
  | succ j ih =>
    conv_rhs => simp only [Process.selected]
    rw [PMF.bind_comm μ (PMF.uniformOfFintype Bool)]
    unfold PrefixExperiment.selectedExperiment
    congr 1
    funext head
    cases head
    · exact ih
    · change ((mixedPrefix μ F).trial j).bind _ = _
      simp only [mixedPrefix, Process.trial, PMF.bind_bind, PMF.bind_map]
      congr 1
      funext i
      congr 1
      funext prior
      cases prior with
      | none => simp [Process.advance]; rfl
      | some s => rfl

end
end OwfCommit.PrefixExecution
