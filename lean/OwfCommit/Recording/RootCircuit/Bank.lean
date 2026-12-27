import OwfCommit.Recording.RootCircuit.Plan
import OwfCommit.Recording.Roots.RootScheduledSetup

/-! Eliminate every retained root slot from the stopped experiment. The
proof is linear in the input matrix and therefore covers coherent inputs. -/
namespace OwfCommit.RootCircuitBank

open ClassicalInteraction Matrix ProverInstruments RecorderInstrument SourceRootReadout
open RetainedWorkspace HeavyWorkspaceSender RootRepairGate TrialDilation
open HeavyPhysicalRoot HeavyHistoryWorkspace RootCircuitPlan
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open private OwfCommit.HeavyRetainedRead.slot_at from OwfCommit.Recording.HeavySources.RetainedRead
open private OwfCommit.HeavyReachableWindow.unit_injective from OwfCommit.Recording.HeavySources.ReachableWindow
open private OwfCommit.HeavyPhysicalRoot.WindowSteps OwfCommit.HeavyPhysicalRoot.WindowSteps.cycle
  OwfCommit.HeavyPhysicalRoot.plan_window_steps from OwfCommit.Recording.HeavySources.PhysicalRoot
open private OwfCommit.FreshRootStopped.withEntrance_cycles from OwfCommit.Recording.Roots.FreshRootStopped

variable {d : ℕ} {A E : Type} [Fintype A] [Fintype E] (J : Instrument (Option A) d)
  (slots ref : ℕ) [NeZero slots]
local notation "full" => (dim J slots ref)
local notation "L" => (retainedLayout J slots ref)
local notation "H" => (active J slots ref)

theorem head_blank (ρ : Operator full) (h : BlankAt J slots ref 0 ρ) :
    (H).reduce ρ = init J * (L).reduce ρ * (init J)ᴴ := by
  let σ := (H).reduce ρ
  let z := InstrumentDilation.blank J
  have outside (a b : Fin d) (u v : Work J) (bad : u ≠ z ∨ v ≠ z) :
      σ (finProdFinEquiv (a,u)) (finProdFinEquiv (b,v)) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    let p := (H).coordinates.symm (finProdFinEquiv (a,u),w)
    let q := (H).coordinates.symm (finProdFinEquiv (b,v),w)
    have hh := h ((Fintype.equivFin _).symm p) ((Fintype.equivFin _).symm q)
    simp only [Equiv.apply_symm_apply] at hh
    apply hh
    change _ ≠ InstrumentDilation.blank J ∨ _ ≠ InstrumentDilation.blank J
    erw [OwfCommit.HeavyRetainedRead.slot_at J slots ref 0 a u w,
      OwfCommit.HeavyRetainedRead.slot_at J slots ref 0 b v w]
    exact bad
  have principal (a b : Fin d) :
      (L).reduce ρ a b = σ (finProdFinEquiv (a,z)) (finProdFinEquiv (b,z)) := by
    rw [sender_reduce]
    change (∑ s, σ (finProdFinEquiv (a,s)) (finProdFinEquiv (b,s))) = _
    exact Finset.sum_eq_single z (fun k _ hk => outside a b k k (Or.inl hk)) (by simp)
  change σ = _
  ext i j : 1
  obtain ⟨⟨a,u⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b,v⟩,rfl⟩ := finProdFinEquiv.surjective j
  by_cases hu : u = z <;> by_cases hv : v = z
  · subst u; subst v
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,z,ite_mul,mul_ite,principal]
  · rw [outside a b u v (Or.inr hv)]
    unfold z at hv
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,hv]
  · rw [outside a b u v (Or.inl hu)]
    unfold z at hu
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,hu]
  · rw [outside a b u v (Or.inl hu)]
    unfold z at hu
    simp [TrialDilation.init,InstrumentDilation.zeroEmbedding,Matrix.mul_apply,
      Matrix.conjTranspose_apply,hu]

variable (estimate : Unit → Instrument E d) (value : E → ℝ) (tol : ℝ) (fuel : ℕ)
  (reference : Fin ref)

abbrev prepare (m : ℕ) := InstrumentComposition.sample (PMF.pure ()) m
abbrev physical := HeavyPhysicalRoot.plan J slots ref (prepare d) estimate
  (callback J slots ref estimate value tol fuel reference)
abbrev fresh := FreshRootStopped.fresh J slots ref
  (physical J slots ref estimate value tol fuel reference)

local notation "P" => (physical J slots ref estimate value tol fuel reference)
local notation "Q" => (fresh J slots ref estimate value tol fuel reference)

def cycle (z : E × Option A) (ρ : Operator d) : Operator d :=
  (working J).reduce (localBranch J estimate value tol fuel id z.2 () z.1
    (branchOperator (activeEstimate J estimate ()) z.1 (init J * ρ * (init J)ᴴ)))

local notation "step" => (cycle J estimate value tol fuel)

theorem cycle_reduce (z : E × Option A) (ρ : Operator full) (h : BlankAt J slots ref 0 ρ) :
    (L).reduce (branchOperator ((P).cycle ()) z ρ) = step z ((L).reduce ρ) := by
  obtain ⟨e,a⟩ := z
  let B := branchOperator (liftEstimate J slots ref (estimate ())) e ρ
  have eq : branchOperator ((P).cycle ()) (e,a) ρ =
      groupedDensity J slots ref estimate value tol fuel reference id a () e B := by
    unfold groupedDensity
    have cy := HeavyPhysicalRoot.cycle_branch J slots ref (prepare d) estimate
      (callback J slots ref estimate value tol fuel reference) () e a (unitReference ρ)
    rw [unitReference_branch, unitReference_branch (liftEstimate J slots ref (estimate ())) e] at cy
    have eqr := grouped_branch J slots ref estimate value tol fuel reference id a () e (unitReference B)
    rw [eqr]
    rw [show HeavyPhysicalRoot.plan J slots ref (prepare d) estimate
      (callback J slots ref estimate value tol fuel reference) = P from rfl] at cy
    have obs := observed_grouped J slots ref reference id a
    simp only [Function.id_comp] at obs
    unfold callback at cy
    rw [obs] at cy
    exact congrArg (fun T : JointOperator full 1 => T.submatrix (fun i => (i,0)) (fun i => (i,0))) cy
  rw [eq,cycle_grouped_reduce J slots ref estimate value tol fuel reference id a () e ρ, head_blank J slots ref ρ h]
  rfl

theorem cycle_window (z : E × Option A) (used : ℕ) (ρ : Operator full)
    (h : Window J slots ref used ρ) :
    Window J slots ref (used+1) (branchOperator ((P).cycle ()) z ρ) :=
  OwfCommit.HeavyPhysicalRoot.WindowSteps.cycle
    (OwfCommit.HeavyPhysicalRoot.plan_window_steps J slots ref (prepare d) estimate
      (callback J slots ref estimate value tol fuel reference)) () z used ρ h

theorem cycles_reduce (j : ℕ) (h : History E A j) (used : ℕ) (ρ : Operator full)
    (fit : used + j ≤ slots) (win : Window J slots ref used ρ) :
    (L).reduce (branchOperator ((P).runCycles () j) h ρ) = iterate step j h ((L).reduce ρ) := by
  induction j generalizing used ρ with
  | zero =>
    cases h
    have eq := (unitReference_branch ((P).runCycles () 0) () ρ).symm.trans
      ((P).prefix_zero_branch () (unitReference ρ))
    rw [OwfCommit.HeavyReachableWindow.unit_injective eq]
    rfl
  | succ j ih =>
    obtain ⟨z,h⟩ := h
    have eq := (unitReference_branch ((P).runCycles () (j+1)) (z,h) ρ).symm.trans
      ((P).prefix_succ_branch () j z h (unitReference ρ))
    simp only [unitReference_branch] at eq
    rw [OwfCommit.HeavyReachableWindow.unit_injective eq,
      ih h (used+1) _ (by omega)
        (cycle_window J slots ref estimate value tol fuel reference z used ρ win),
      cycle_reduce J slots ref estimate value tol fuel reference z ρ
        (win 0 (by rw [Fin.val_zero]; omega))]
    rfl


omit [NeZero slots] in
private theorem stopped_raw {W : ℕ} [NeZero W] (U : Plan Unit E A full) (j : Fin W)
    (h : History E A j.val) (y : E) (ρ : Operator full) :
    branchOperator ((FreshRootStopped.fresh J slots ref U).liveStopped W) ⟨(),j,h,y⟩ ρ =
      (W : ℝ)⁻¹ • branchOperator (U.estimate ()) y (branchOperator (U.runCycles () j.val) h
        (branchOperator (FreshRootStopped.fresh J slots ref U).root () ρ)) := by
  have eq := (FreshRootStopped.fresh J slots ref U).liveStopped_branch W () j h y (unitReference ρ)
  rw [Plan.liveStoppedAt_branch] at eq
  dsimp only [FreshRootStopped.fresh] at eq
  rw [OwfCommit.FreshRootStopped.withEntrance_cycles] at eq
  simp only [unitReference_branch] at eq
  ext a b : 1
  simpa only [unitReference,Matrix.submatrix_apply,Matrix.smul_apply,
    FreshRootStopped.fresh,FreshRootStopped.withEntrance] using
    (congrArg (fun M : JointOperator full 1 => M (a,0) (b,0)) eq)

theorem stopped_reduce {W : ℕ} [NeZero W] (fit : W ≤ slots) (j : Fin W)
    (h : History E A j.val) (y : E) (ρ : Operator full) :
    (L).reduce (branchOperator ((Q).liveStopped W) ⟨(),j,h,y⟩ ρ) =
      (W : ℝ)⁻¹ • branchOperator (estimate ()) y (iterate step j.val h ((L).reduce ρ)) := by
  have raw := stopped_raw J slots ref P j h y ρ
  have root : (L).reduce (branchOperator (Q).root () ρ) = (L).reduce ρ := by
    refine (RootBankResetReference.afterRoot_reduce J slots ref (P).root () ρ).trans ?_
    refine (reduce_branch L (prepare d) () ρ).trans ?_
    simpa only [Fintype.sum_unique] using FreshRootEntrance.sample_preserves (PMF.pure ()) ((L).reduce ρ)
  let input := branchOperator (Q).root () ρ
  let mid := branchOperator ((P).runCycles () j.val) h input
  have win : Window J slots ref 0 input :=
    RootBankReset.afterRoot_window J slots ref (P).root () ρ
  have red : (L).reduce mid = iterate step j.val h ((L).reduce ρ) :=
    (cycles_reduce J slots ref estimate value tol fuel reference j.val h 0 input
      (by omega) win).trans (congrArg (iterate step j.val h) root)
  refine (congrArg (L).reduce raw).trans ?_
  refine ((L).reduce_smul (W : ℝ)⁻¹ (branchOperator ((P).estimate ()) y mid)).trans ?_
  exact congrArg (fun B : Operator d => (W : ℝ)⁻¹ • B)
    ((reduce_branch L (estimate ()) y mid).trans (congrArg (branchOperator (estimate ()) y) red))


end
end OwfCommit.RootCircuitBank
