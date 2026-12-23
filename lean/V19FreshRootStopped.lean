import V19RootBankReset

/-! The operative root reset can establish the blank window after the
entrance instrument. A reached stopped branch needs no condition on the
incoming state. -/
namespace OwfCommit.V19FreshRootStopped

open ClassicalInteraction ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution V19RetainedWorkspace V19HeavyPhysicalRoot
open scoped Classical
noncomputable section

open private OwfCommit.V19HeavyPhysicalRoot.WindowSteps OwfCommit.V19HeavyPhysicalRoot.cycles_window
  OwfCommit.V19HeavyPhysicalRoot.plan_window_steps OwfCommit.V19HeavyPhysicalRoot.WindowSteps.estimate
  from V19HeavyPhysicalRoot
open private OwfCommit.V19HeavyReachableWindow.blank_smul from V19HeavyReachableWindow

variable {d : ℕ} {X Ω E Y : Type} [Fintype X] [Fintype Ω] [Fintype E] [Fintype Y]
  (J : Instrument X d) (slots ref : ℕ)

private abbrev bank := dim J slots ref

/-- Replace only the entrance instrument of a retained-slot root plan. -/
def withEntrance (P : Plan Ω E Y (bank J slots ref)) (entrance : Instrument Ω (bank J slots ref)) :
    Plan Ω E Y (bank J slots ref) := { P with root := entrance }

private theorem withEntrance_cycles (P : Plan Ω E Y (bank J slots ref))
    (entrance : Instrument Ω (bank J slots ref)) (ω : Ω) (k : ℕ) :
    (withEntrance J slots ref P entrance).runCycles ω k = P.runCycles ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Plan.runCycles,Plan.runCycles,ih]
    rfl

private theorem branch_window (P : Plan Ω E Y (bank J slots ref))
    (steps : OwfCommit.V19HeavyPhysicalRoot.WindowSteps J slots ref P)
    (entrance : Instrument Ω (bank J slots ref))
    (starts : ∀ ω ρ, Window J slots ref 0 (branchOperator entrance ω ρ))
    (T : ℕ) [NeZero T] (z : StoppedOutcome Ω E Y T) (ρ : Operator (bank J slots ref)) :
    Window J slots ref z.2.1.val (branchOperator ((withEntrance J slots ref P entrance).liveStopped T) z ρ) := by
  rcases z with ⟨ω,k,h,e⟩
  let Q := withEntrance J slots ref P entrance
  have eq := Q.liveStopped_branch T ω k h e (unitReference ρ)
  rw [Plan.liveStoppedAt_branch] at eq
  dsimp only [Q] at eq
  rw [withEntrance_cycles] at eq
  simp only [unitReference_branch] at eq
  have equal : branchOperator (Q.liveStopped T) ⟨ω,k,h,e⟩ ρ =
    (T : ℝ)⁻¹ • branchOperator (P.estimate ω) e
      (branchOperator (P.runCycles ω k.val) h (branchOperator entrance ω ρ)) := by
    ext a b : 1
    simpa only [unitReference,Matrix.submatrix_apply,Matrix.smul_apply,Q,withEntrance] using
      (congrArg (fun M : JointOperator (bank J slots ref) 1 => M (a,0) (b,0)) eq)
  change Window J slots ref k.val (branchOperator (Q.liveStopped T) ⟨ω,k,h,e⟩ ρ)
  rw [equal]
  intro j live
  apply OwfCommit.V19HeavyReachableWindow.blank_smul J slots ref
  apply OwfCommit.V19HeavyPhysicalRoot.WindowSteps.estimate steps
  have rest := OwfCommit.V19HeavyPhysicalRoot.cycles_window J slots ref P steps ω k.val h 0 _ (starts ω ρ)
  exact rest j (by simpa only [Nat.zero_add] using live)

/-- With an entrance which establishes a fresh window, the actual
uniformly stopped posterior has exactly the remaining slots blank. -/
private theorem stopped_window_ofEntrance (P : Plan Ω E Y (bank J slots ref))
    (steps : OwfCommit.V19HeavyPhysicalRoot.WindowSteps J slots ref P)
    (entrance : Instrument Ω (bank J slots ref))
    (starts : ∀ ω ρ, Window J slots ref 0 (branchOperator entrance ω ρ))
    (T : ℕ) [NeZero T] (ρ : State (bank J slots ref)) {z : StoppedOutcome Ω E Y T}
    {σ : State (bank J slots ref)}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((withEntrance J slots ref P entrance).liveStopped T) ρ).support) :
    Window J slots ref z.2.1.val σ.density := by
  rw [V19RecorderInstrument.measured_posterior _ _ seen]
  intro j live
  exact OwfCommit.V19HeavyReachableWindow.blank_smul J slots ref j _ _
    (branch_window J slots ref P steps entrance starts T z ρ.density j live)

/-- At each root entrance, reset the private root workspaces before
the first estimate while retaining the original preparation label. -/
def fresh (P : Plan Ω E Y (bank J slots ref)) : Plan Ω E Y (bank J slots ref) :=
  withEntrance J slots ref P (V19RootBankReset.afterRoot J slots ref P.root)

section Physical

variable {A : Type} [Fintype A] (I : Instrument (Option A) d) [NeZero slots]
  (prepare : Instrument Ω d) (estimate : Ω → Instrument E d)
  (repair : Ω → E → Matrix (Fin (dim I slots ref)) (Fin (dim I slots ref)) ℂ →
    Instrument Unit (d * InstrumentDilation.workspace I))

local notation "P" => (V19HeavyPhysicalRoot.plan I slots ref prepare estimate repair)

/-- Every supported posterior of the reset physical root retains the
unused blank window, for an arbitrary incoming state. -/
theorem stopped_window (T : ℕ) [NeZero T] (ρ : State (dim I slots ref))
    {z : StoppedOutcome Ω E A T} {σ : State (dim I slots ref)}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((fresh I slots ref P).liveStopped T) ρ).support) :
    Window I slots ref z.2.1.val σ.density :=
  stopped_window_ofEntrance I slots ref P
    (OwfCommit.V19HeavyPhysicalRoot.plan_window_steps I slots ref prepare estimate repair)
    (V19RootBankReset.afterRoot I slots ref (P).root)
    (V19RootBankReset.afterRoot_window I slots ref (P).root) T ρ seen

/-- The chosen root trial uses a blank slot whenever the finite bank
covers the entire possible stop range. -/
theorem stopped_blank (T : ℕ) [NeZero T] (fits : T ≤ slots) (ρ : State (dim I slots ref))
    {z : StoppedOutcome Ω E A T} {σ : State (dim I slots ref)}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((fresh I slots ref P).liveStopped T) ρ).support) :
    BlankAt I slots ref 0 σ.density := by
  apply stopped_window slots ref I prepare estimate repair T ρ seen 0
  have live := z.2.1.isLt
  change 0 + z.2.1.val < slots
  omega

end Physical

end
end OwfCommit.V19FreshRootStopped
