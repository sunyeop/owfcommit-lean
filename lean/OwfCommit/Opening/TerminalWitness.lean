import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.DeriveFintype

/-! The terminal comparison in the proof of Theorem 6.1, at a fixed transcript
and external target. Basis indices may include unobserved workspace and a
reference. A continuation is given by its isometric dilation. -/

namespace OwfCommit.TerminalWitness

noncomputable section

open scoped BigOperators

structure Opening (Index Witness : Type*) where
  valid : Bool
  index : Index
  witness : Witness

structure Record (Index Obs : Type*) where
  valid : Bool
  index : Index
  observed : Obs
  deriving DecidableEq, Fintype

variable {I O Z W Y L : Type*}

def observe (φ : W → Y) (o : Opening Z W) : Record Z Y :=
  ⟨o.valid, o.index, φ o.witness⟩

abbrev State (I : Type*) := EuclideanSpace ℂ I

/-- Born mass of the accepting computational-basis coordinates. -/
def eventMass [Fintype I] (accepts : I → Prop) (ψ : State I) : ℝ := by
  classical exact ∑ i, if accepts i then ‖ψ i‖ ^ 2 else 0

theorem eventMass_le [Fintype I] (accepts : I → Prop) (ψ : State I) :
    eventMass accepts ψ ≤ ‖ψ‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : accepts i <;> simp [h]

/-- Reading a full witness partitions the squared norm, even when many basis
    indices (for example, reference indices) give the same witness. -/
theorem fullWitnessMass [Fintype I] [Fintype W] (witness : I → W) (ψ : State I) :
    (∑ w, eventMass (fun i => witness i = w) ψ) = ‖ψ‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  unfold eventMass
  rw [Finset.sum_comm]
  simp

/-- The unnormalized vector after observing validity, the index, and φ(w). -/
def recordState [Fintype I] (first : I → Opening Z W) (φ : W → Y)
    (r : Record Z Y) (ψ : State I) : State I := by
  classical exact WithLp.toLp 2 (fun i => if observe φ (first i) = r then ψ i else 0)

section Experiments

variable [Fintype I] [Fintype O] [Fintype W]

/-- Data for the terminal invocation. The transcript fixes the label map.
    The observed first record may control the continuation. -/
structure Experiment (I O Z W Y L : Type*) [Fintype I] [Fintype O] where
  label : Z → L
  observation : W → Y
  good : L → Y → Prop
  first : I → Opening Z W
  last : O → Opening Z W
  resume : Record Z Y → State I →ₗᵢ[ℂ] State O

variable (e : Experiment I O Z W Y L)

/-- CHV returns the observed value from the target endpoint if the two
    openings pass verification and their indices differ. -/
def originalBranch (V : L) (r : Record Z Y) (ψr : State I) : ℝ :=
  eventMass (fun o =>
    let t := observe e.observation (e.last o)
    r.valid = true ∧ t.valid = true ∧ r.index ≠ t.index ∧
      ((e.label r.index = V ∧ e.good V r.observed) ∨
       (e.label t.index = V ∧ e.good V t.observed))) (e.resume r ψr)

/-- On a valid first match, read the first witness in full. On any other
    valid first record, read the final witness after the same continuation. -/
def modifiedBranch (V : L) (r : Record Z Y) (ψr : State I) : ℝ := by
  classical
  exact if r.valid = true then
    if e.label r.index = V then
      ∑ w, if e.good V (e.observation w) then
        eventMass (fun i => (e.first i).witness = w) ψr else 0
    else
      eventMass (fun o =>
        let t := observe e.observation (e.last o)
        t.valid = true ∧ e.label t.index = V ∧ e.good V t.observed) (e.resume r ψr)
  else 0

/-- On a valid first record with another label, the two terminal tests have
    identical accepting outcomes and use the same post-measurement vector. -/
theorem nonmatchingBranch_eq (V : L) (r : Record Z Y) (ψr : State I)
    (hv : r.valid = true) (hm : e.label r.index ≠ V) :
    originalBranch e V r ψr = modifiedBranch e V r ψr := by
  classical
  simp only [originalBranch, modifiedBranch, hv, hm, ite_true, ite_false]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro o _
  have hidx : e.label (e.last o).index = V → r.index ≠ (e.last o).index :=
    fun ht heq => hm ((congrArg e.label heq).trans ht)
  by_cases ht : e.label (e.last o).index = V
  · simp [observe, ht, hidx ht]
  · simp [observe, ht]

/-- On a first record satisfying Good, every witness in its support satisfies
    Good. Summing the successful full-witness outcomes gives the whole block. -/
theorem matchingWitnessMass (V : L) (r : Record Z Y) (ψ : State I)
    (hv : r.valid = true) (hm : e.label r.index = V) (hg : e.good V r.observed) :
    modifiedBranch e V r (recordState e.first e.observation r ψ) =
      ‖recordState e.first e.observation r ψ‖ ^ 2 := by
  classical
  simp only [modifiedBranch, hv, hm, ite_true]
  rw [← fullWitnessMass (fun i => (e.first i).witness)]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : e.good V (e.observation w)
  · simp [hw]
  simp only [hw, ite_false]
  symm
  unfold eventMass
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (e.first i).witness = w
  · have hrec : observe e.observation (e.first i) ≠ r := by
      intro h
      have hobs : e.observation w = r.observed := by
        simpa [observe, hi] using congrArg (fun a : Record Z Y => a.observed) h
      exact hw (hobs.symm ▸ hg)
    simp [hi, recordState, hrec]
  · simp [hi]

variable [Fintype Z] [Fintype Y]

/-- Summing over the classical first record retains its original Born weight. -/
def originalSuccess (V : L) (ψ : State I) : ℝ :=
  ∑ r, originalBranch e V r (recordState e.first e.observation r ψ)

def modifiedSuccess (V : L) (ψ : State I) : ℝ :=
  ∑ r, modifiedBranch e V r (recordState e.first e.observation r ψ)

theorem terminalSuccess_le (hlabel : Function.Injective e.label) (V : L) (ψ : State I) :
    originalSuccess e V ψ ≤ modifiedSuccess e V ψ := by
  classical
  apply Finset.sum_le_sum
  intro r _
  by_cases hv : r.valid = true
  · by_cases hm : e.label r.index = V
    · by_cases hg : e.good V r.observed
      · rw [matchingWitnessMass e V r ψ hv hm hg]
        apply (eventMass_le _ _).trans
        rw [LinearIsometry.norm_map]
      · have hzero : ∀ o, r.index ≠ (e.last o).index → e.label (e.last o).index ≠ V := by
          intro o hne ht
          exact hne (hlabel (hm.trans ht.symm))
        have hpos : 0 ≤ modifiedBranch e V r (recordState e.first e.observation r ψ) := by
          simp only [modifiedBranch, hv, hm, ite_true]
          apply Finset.sum_nonneg
          intro w _
          split
          · exact Finset.sum_nonneg (fun i _ => by split <;> positivity)
          · exact le_rfl
        refine le_trans (le_of_eq ?_) hpos
        unfold originalBranch eventMass
        apply Finset.sum_eq_zero
        intro o _
        by_cases hi : r.index = (e.last o).index
        · simp [observe, hi]
        · simp [observe, hg, hzero o hi]
    · exact (nonmatchingBranch_eq e V r _ hv hm).le
  · simp [originalBranch, modifiedBranch, eventMass, hv]

/-- An ensemble of terminal states may also carry subnormalized branch weights. -/
theorem ensemble_terminalSuccess_le {K : Type*} [Fintype K]
    (hlabel : Function.Injective e.label) (V : L)
    (weight : K → ℝ) (hw : ∀ k, 0 ≤ weight k) (states : K → State I) :
    (∑ k, weight k * originalSuccess e V (states k)) ≤
      ∑ k, weight k * modifiedSuccess e V (states k) := by
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (terminalSuccess_le e hlabel V (states k)) (hw k)

end Experiments
end
end OwfCommit.TerminalWitness
