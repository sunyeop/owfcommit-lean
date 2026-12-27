import OwfCommit.Recording.Roots.FreshRootStopped
import OwfCommit.Recording.HeavySources.WorkspaceReflection

/-! Keep the original physical root cycle and trial wiring after replacing
the entrance. Tensor the same measured operations with the retained
source bank, while allowing an arbitrary external reference. -/
namespace OwfCommit.FreshRootProgram

open Matrix ClassicalInteraction ProverInstruments RecorderInstrument
open RetainedWorkspace HeavyWorkspaceSender
open scoped Classical Kronecker
noncomputable section

open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

section Entrance

variable {d : ℕ} {X C Ω E A : Type} [Fintype X] [Fintype Ω] [Fintype E] [Fintype A]
  [DecidableEq A] (J : Instrument X d) (slots ref : ℕ)

/-- Reinitializing the private root workspaces changes the entrance.
The existing physical gate, decoder, conditional fix and guessing test
still witness the actual cycle and trial identities. -/
def fresh {P : C → Plan Ω E A (dim J slots ref)} (R : RecorderRepairCost.Program P) :
    RecorderRepairCost.Program (fun c => FreshRootStopped.fresh J slots ref (P c)) where
  gate := R.gate
  read := R.read
  fix := R.fix
  guess := R.guess
  cycle := R.cycle
  trialTrace := R.trialTrace

end Entrance

section Physical

variable {d : ℕ} {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A]
  (J : Instrument (Option A) d) (slots ref : ℕ) [NeZero slots]
  (prepare : Instrument Ω d) (estimate : Ω → Instrument E d)
  (repair : Ω → E → Operator (dim J slots ref) → Instrument Unit (d * InstrumentDilation.workspace J))
  (guess : Ω → Instrument Bool d)

/-- The reset physical root uses the same complete program as its
original retained-bank plan on every cycle after entrance. -/
def physical : RecorderRepairCost.Program (fun _ : Unit => FreshRootStopped.fresh J slots ref
    (HeavyPhysicalRoot.plan J slots ref prepare estimate repair)) :=
  fresh J slots ref (HeavyPhysicalRoot.program J slots ref prepare estimate repair guess)

end Physical

section Reference

variable {d w r : ℕ} (L : Layout d w)

private def rearrange : Fin L.dim × Fin r ≃ Fin d × Fin (w*r) :=
  (Equiv.prodCongr L.coordinates (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv))

private def unpack (ρ : JointOperator L.dim r) : JointOperator d (w*r) :=
  ρ.submatrix (rearrange L).symm (rearrange L).symm

private theorem unpack_injective : Function.Injective (unpack L (r := r)) := by
  intro ρ σ e
  ext a b : 1
  simpa only [unpack,Matrix.submatrix_apply,Equiv.symm_apply_apply] using
    congrArg (fun M : JointOperator d (w*r) => M (rearrange L a) (rearrange L b)) e

private theorem unpack_trace (ρ : JointOperator L.dim r) : (unpack L ρ).trace = ρ.trace :=
  (rearrange L).symm.sum_comp (fun z => ρ z z)

private theorem unpack_mul (ρ σ : JointOperator L.dim r) :
    unpack L (ρ*σ) = unpack L ρ * unpack L σ :=
  (Matrix.submatrix_mul_equiv ρ σ (rearrange L).symm (rearrange L).symm (rearrange L).symm).symm

private theorem unpack_adj (ρ : JointOperator L.dim r) : unpack L ρᴴ = (unpack L ρ)ᴴ := by
  simp only [unpack,Matrix.conjTranspose_submatrix]

private theorem rearrange_inv (a : Fin d) (s : Fin w) (u : Fin r) :
    (rearrange L).symm (a,finProdFinEquiv (s,u)) = (L.coordinates.symm (a,s),u) := by
  apply (rearrange L).injective
  rw [Equiv.apply_symm_apply]
  simp [rearrange]

private theorem unpack_kraus (K : Operator d) :
    unpack L (extendReference L.dim r (L.extend L K)) = extendReference d (w*r) K := by
  ext ⟨a,u⟩ ⟨b,v⟩ : 1
  obtain ⟨⟨s,u⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨t,v⟩,rfl⟩ := finProdFinEquiv.surjective v
  rw [unpack,Matrix.submatrix_apply,rearrange_inv,rearrange_inv]
  change ((L.extend L K) ⊗ₖ (1 : Operator r))
    (L.coordinates.symm (a,s),u) (L.coordinates.symm (b,t),v) =
    (K ⊗ₖ (1 : Operator (w*r))) (a,finProdFinEquiv (s,u)) (b,finProdFinEquiv (t,v))
  simp only [Matrix.kronecker_apply,Layout.extend_entry,Matrix.one_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  by_cases hs : s = t <;> by_cases hu : u = v <;> simp [hs,hu]

private theorem unpack_branch {Y : Type} [Fintype Y] (K : Instrument Y d) (y : Y)
    (ρ : JointOperator L.dim r) : unpack L ((instrument L K).branch y ρ) = K.branch y (unpack L ρ) := by
  unfold Instrument.branch
  have sum (M : Fin (K.rank y) → JointOperator L.dim r) :
      unpack L (∑ j, M j) = ∑ j, unpack L (M j) := by
    ext a b : 1
    simp only [unpack,Matrix.submatrix_apply,Matrix.sum_apply]
  change unpack L (∑ j, extendReference L.dim r (L.extend L (K.kraus y j)) * ρ *
    (extendReference L.dim r (L.extend L (K.kraus y j)))ᴴ) = _
  simp only [sum,unpack_mul,unpack_adj,unpack_kraus]

private def readLift {Y : Type} (read : Fin d → Y) (a : Fin L.dim) : Y := read (L.coordinates a).1

private theorem projector_lift {Y : Type} [DecidableEq Y]
    (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y) :
    GroupedRepair.projector (HeavyWorkspaceReflection.unitary L U) (readLift L read) y =
      L.extend L (GroupedRepair.projector U read y) := by
  have select_eq : L.extend L (OwfCommit.GroupedRepair.select read y) =
      OwfCommit.GroupedRepair.select (readLift L read) y := by
    ext p q : 1
    obtain ⟨⟨a,s⟩,rfl⟩ := L.coordinates.symm.surjective p
    obtain ⟨⟨b,t⟩,rfl⟩ := L.coordinates.symm.surjective q
    rw [Layout.extend_entry]
    by_cases e : a = b <;> by_cases h : s = t <;>
      simp [OwfCommit.GroupedRepair.select,readLift,e,h]
  change (L.extend L (U : Operator d))ᴴ * OwfCommit.GroupedRepair.select (readLift L read) y *
    L.extend L (U : Operator d) = L.extend L ((U : Operator d)ᴴ * OwfCommit.GroupedRepair.select read y * U)
  rw [Layout.extend_mul L L L,Layout.extend_mul L L L,← Layout.extend_adj,select_eq]

private theorem unpack_measure {Y : Type} [Fintype Y] [DecidableEq Y]
    (U : unitaryGroup (Fin d) ℂ) (read : Fin d → Y) (y : Y) (ρ : JointOperator L.dim r) :
    unpack L ((GroupedRepair.measure (HeavyWorkspaceReflection.unitary L U) (readLift L read)).branch y ρ) =
      (GroupedRepair.measure U read).branch y (unpack L ρ) := by
  simp only [GroupedRepair.measure_branch,projector_lift,unpack_mul,unpack_adj,unpack_kraus]

private def restrict (z : Fin w) (M : Operator L.dim) : Operator d :=
  M.submatrix (fun a => L.coordinates.symm (a,z)) (fun a => L.coordinates.symm (a,z))

private theorem restrict_extend (z : Fin w) (K : Operator d) : restrict L z (L.extend L K) = K := by
  ext a b : 1
  simp [restrict,Layout.extend_entry]

end Reference

section Retained

variable {d : ℕ} {X C Ω E A : Type} [Fintype X] [Fintype Ω] [Fintype E] [Fintype A]
  [DecidableEq A] (J : Instrument X d) (slots ref : ℕ) (reference : Fin ref)
  {P : C → Plan Ω E A d} (R : RecorderRepairCost.Program P)

local notation "L" => (retainedLayout J slots ref)
local notation "zero" => (retainedBlank J slots ref reference)
local notation "P₊" => (fun c => HeavyReachableWindow.liftPlan J slots ref (P c))

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the actual program across the native outer-source slot layout.
The projector supplied to the small repair is exactly the native
observed projector on every physical measurement outcome. -/
def retained : RecorderRepairCost.Program P₊ where
  gate c ω := HeavyWorkspaceReflection.unitary L (R.gate c ω)
  read c ω := readLift L (R.read c ω)
  fix c ω e M := instrument L (R.fix c ω e (restrict L zero M))
  guess c ω := instrument L (R.guess c ω)
  cycle := by
    intro c ω e a r ρ
    change JointOperator (L).dim r at ρ
    apply unpack_injective L (r := r)
    rw [Plan.cycle_branch,Plan.terminal_branch]
    change unpack L ((instrument L ((P c).repair ω e a)).branch ()
      ((instrument L ((P c).reverse ω a)).branch () ((instrument L ((P c).trial ω)).branch a
        ((instrument L ((P c).estimate ω)).branch e ρ)))) =
      unpack L (GroupedRepair.repaired (HeavyWorkspaceReflection.unitary L (R.gate c ω))
        (readLift L (R.read c ω)) (fun M => instrument L (R.fix c ω e (restrict L zero M))) a
        ((instrument L ((P c).estimate ω)).branch e ρ))
    simp only [unpack_branch]
    rw [← (P c).terminal_branch,← (P c).cycle_branch,R.cycle c ω e a]
    simp only [GroupedRepair.repaired,projector_lift,restrict_extend,unpack_branch,unpack_measure]
  trialTrace := by
    intro c ω a r ρ
    change JointOperator (L).dim r at ρ
    change ((instrument L ((P c).trial ω)).branch a ρ).trace =
      ((GroupedRepair.measure (HeavyWorkspaceReflection.unitary L (R.gate c ω))
        (readLift L (R.read c ω))).branch a ρ).trace
    calc
      _ = (((P c).trial ω).branch a (unpack L ρ)).trace :=
        (unpack_trace L _).symm.trans (congrArg Matrix.trace (unpack_branch L ((P c).trial ω) a ρ))
      _ = ((GroupedRepair.measure (R.gate c ω) (R.read c ω)).branch a (unpack L ρ)).trace :=
        R.trialTrace c ω a (unpack L ρ)
      _ = _ := (congrArg Matrix.trace (unpack_measure L (R.gate c ω) (R.read c ω) a ρ)).symm.trans
        (unpack_trace L _)

end Retained


end
end OwfCommit.FreshRootProgram
