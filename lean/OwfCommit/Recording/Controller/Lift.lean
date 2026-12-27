import OwfCommit.Recording.RepairOperations.Shift
import OwfCommit.Recording.Controller.Action

/-! The retained root experiment is a spectator on every source-bank slot.
These laws keep all off-diagonal entries of the fresh subspace. -/
namespace OwfCommit.RecorderControllerLift

open Matrix ClassicalInteraction HeavyHistoryWorkspace RetainedWorkspace
open ProverInstruments HeavyWorkspaceSender RecorderInstrument SourceRootReadout
open RepairOperation HeavyReachableWindow RecorderControllerAction
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {X Y Ω E : Type} [Fintype X] [Fintype Y] [Fintype Ω] [Fintype E]

def focus (K : Instrument Y d) (y : Y) (B : Operator d) : Operator d :=
  ∑ j, (K.kraus y j)ᴴ * B * K.kraus y j

theorem focus_trace (K : Instrument Y d) (y : Y) (B ρ : Operator d) :
    (focus K y B * ρ).trace = (B * branchOperator K y ρ).trace := by
  simp only [focus,branchOperator,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (K.kraus y i)ᴴ]
  simp only [Matrix.mul_assoc]

private theorem trace_ext {M N : Operator d} (h : ∀ ρ : Operator d, (M * ρ).trace = (N * ρ).trace) :
    M = N := by
  ext i j : 1
  simpa [Matrix.trace_mul_single] using h (Matrix.single j i 1)

private theorem unit_inj : Function.Injective (unitReference (d := d)) := by
  intro M N h
  ext i j : 1
  exact congrArg (fun B : JointOperator d 1 => B (i,0) (j,0)) h

variable (P : Plan Ω E Y d) (ω : Ω)

theorem cycle (e : E) (y : Option Y) (B : Operator d) :
    focus (P.cycle ω) (e,y) B =
      focus (P.estimate ω) e (focus (P.trial ω) y (focus (P.reverse ω y) ()
        (focus (P.repair ω e y) () B))) := by
  apply trace_ext
  intro ρ
  simp only [focus_trace]
  have h := P.cycle_branch ω e y (unitReference ρ)
  rw [Plan.terminal_branch] at h
  simp only [unitReference_branch] at h
  rw [unit_inj h]

theorem start (B : Operator d) : focus (P.runCycles ω 0) () B = B := by
  apply trace_ext
  intro ρ
  rw [focus_trace]
  have h := P.prefix_zero_branch ω (unitReference ρ)
  rw [unitReference_branch] at h
  rw [unit_inj h]

theorem next (n : ℕ) (z : E × Option Y) (g : History E Y n) (B : Operator d) :
    focus (P.runCycles ω (n+1)) (z,g) B =
      focus (P.cycle ω) z (focus (P.runCycles ω n) g B) := by
  apply trace_ext
  intro ρ
  simp only [focus_trace]
  have h := P.prefix_succ_branch ω n z g (unitReference ρ)
  simp only [unitReference_branch] at h
  rw [unit_inj h]

theorem stop (w : ℕ) [NeZero w] (j : Fin w) (g : History E Y j.val) (e : E) (B : Operator d) :
    focus (P.liveStopped w) ⟨ω,j,g,e⟩ B =
      (w : ℝ)⁻¹ • focus P.root ω (focus (P.runCycles ω j.val) g (focus (P.estimate ω) e B)) := by
  apply trace_ext
  intro ρ
  have h := P.liveStopped_branch w ω j g e (unitReference ρ)
  rw [Plan.liveStoppedAt_branch] at h
  simp only [unitReference_branch] at h
  have eq := congrArg (fun M : JointOperator d 1 => M.submatrix (fun a => (a,0)) (fun a => (a,0))) h
  change branchOperator (P.liveStopped w) ⟨ω,j,g,e⟩ ρ =
    (w : ℝ)⁻¹ • branchOperator (P.estimate ω) e
      (branchOperator (P.runCycles ω j.val) g (branchOperator P.root ω ρ)) at eq
  rw [focus_trace,eq,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul]
  simp only [focus_trace]

variable {J : Instrument X d} {slots r used : ℕ}
local notation "N" => dim J slots r
local notation "L" => retainedLayout J slots r
local notation "P₊" => liftPlan J slots r P

theorem lifted {A : Operator N} {B : Operator d}
    (K : Instrument Y d) (y : Y) (h : Restricts J slots r used A B) :
    Restricts J slots r used (focus (instrument L K) y A) (focus K y B) :=
  restrict_sum (fun j => h.data (K.kraus y j))

theorem cycles (n : ℕ) (g : History E Y n) {A : Operator N} {B : Operator d}
    (h : Restricts J slots r used A B) :
    Restricts J slots r used (focus (P₊.runCycles ω n) g A) (focus (P.runCycles ω n) g B) := by
  induction n with
  | zero => cases g; rw [start,start]; exact h
  | succ n ih =>
    obtain ⟨⟨e,y⟩,g⟩ := g
    rw [next,next,cycle,cycle]
    exact lifted (P.estimate ω) e (lifted (P.trial ω) y (lifted (P.reverse ω y) ()
      (lifted (P.repair ω e y) () (ih g))))

theorem live (w : ℕ) [NeZero w]
    {U : StoppedOutcome Ω E Y w → Operator N} {V : StoppedOutcome Ω E Y w → Operator d}
    (h : ∀ y, Restricts J slots r used (U y) (V y)) :
    Restricts J slots r used (act (P₊.liveStopped w) U) (act (P.liveStopped w) V) := by
  change Restricts J slots r used (∑ y, focus (P₊.liveStopped w) y (U y))
    (∑ y, focus (P.liveStopped w) y (V y))
  apply restrict_sum
  rintro ⟨ω,j,g,e⟩
  rw [stop,stop]
  exact (lifted P.root ω (cycles P ω j.val g (lifted (P.estimate ω) e (h _)))).smul _

end
end OwfCommit.RecorderControllerLift
