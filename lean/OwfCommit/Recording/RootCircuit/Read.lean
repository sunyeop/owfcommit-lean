import OwfCommit.Recording.RootCircuit.Bank
import OwfCommit.Recording.RootCircuit.Dual

/-! A sender-only plan for the fresh root. A cycle first saves the
estimate label, then records the coarse read and repairs that read. -/
namespace OwfCommit.RootCircuitRead

open ClassicalInteraction Matrix SourceRootReadout RepairOperation MeasuredProgramPlan
open RootCircuitPlan RootCircuitDual RootCircuitBank RootRepairGate
open ResponseSamplerLocal (eval_bind eval_map bounded_bind bounded_map)
open HeavyWorkspaceSender TrialSubspace
open RecorderInstrument (History StoppedOutcome)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {d D k p w W l r : ℕ} {A E : Type} [Fintype A] [Fintype E]
  (J : Instrument (Option A) d) (slots ref : ℕ) [NeZero slots]
  (estimate : Unit → Instrument E d) (value : E → ℝ) (tol : ℝ) (fuel : ℕ)
  (reference : Fin ref)

/-- The physical repair for a fixed estimate and observed value. -/
abbrev repairAt (y : E) (z : Option A) :=
  workingRepair J estimate value tol fuel () y
    (UniformEstimateRepair.damage (TrialDilation.forward J) (localRead J id) z)

def singleCycle (L : Run E D k l) (R : E → Run (Option A) D k r) :
    Run (E × Option A) D k (l+r) :=
  TrialSubspace.seq L (fun y => changeLabel (R y) (fun z => (y,z)))

abbrev RecordMatch (y : E) (e : Fin d ↪ Fin D) (K : Run (Option A) D k r) :=
  RecordExact J (localRead J id) (repairAt J estimate value tol fuel y) e K.plan r

theorem singleCycle_matches (e : Fin d ↪ Fin D) (L : Run E D k l)
    (R : E → Run (Option A) D k r) (hl : Exact e L.plan l (estimate ()))
    (hr : ∀ y, RecordExact J (localRead J id) (repairAt J estimate value tol fuel y)
      e (R y).plan r) :
    Matches e (singleCycle L R).plan (l+r) (cycle J estimate value tol fuel) := by
  intro B ρ
  have est := exact_matches e L.plan l (estimate ()) hl
  rw [singleCycle,eval_seq,est,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  have recMatch := record_matches J (localRead J id) (repairAt J estimate value tol fuel y)
    e (R y).plan r (hr y)
  rw [eval_changeLabel,recMatch]
  apply Finset.sum_congr rfl
  intro z _
  unfold cycle
  rw [estimate_init]
  rfl

variable (pow : 2^w = W) (fit : w ≤ k) (L : Run E (2^p) k l)
  (R : E → Run (Option A) (2^p) k r)

def liveAll : Run (StoppedOutcome Unit E A W) (2^p) k (1+(W*(l+r)+l)) :=
  ⟨stopped (l+r) l (singleCycle L R).plan L.plan pow,
    stopped_bounded (l+r) l (singleCycle L R).plan L.plan pow fit (singleCycle L R).bound L.bound⟩

local notation "bank" => (retainedLayout J slots ref)
local notation "Q₀" => (fresh J slots ref estimate value tol fuel reference)

theorem liveAll_exact [NeZero W] (space : W ≤ slots) (e : Fin d ↪ Fin (2^p))
    (hl : Exact e L.plan l (estimate ()))
    (hr : ∀ y, RecordExact J (localRead J id) (repairAt J estimate value tol fuel y)
      e (R y).plan r)
    (B : StoppedOutcome Unit E A W → Operator (2^p)) :
    (bank).extend bank ((eval (liveAll pow fit L R).plan (1+(W*(l+r)+l)) [] B).submatrix e e) =
      ipull ((Q₀).liveStopped W) (fun z => (bank).extend bank ((B z).submatrix e e)) := by
  apply trace_ext
  intro ρ
  have hc := singleCycle_matches J estimate value tol fuel e L R hl hr
  have he := exact_matches e L.plan l (estimate ()) hl
  rw [trace_extend,trace_pull]
  have hstop := stopped_match (l+r) l (cycle J estimate value tol fuel)
    (branchOperator (estimate ())) (singleCycle L R).plan L.plan pow e fit hc he B ((bank).reduce ρ)
  refine hstop.trans ?_
  simp only [StoppedOutcome,Fintype.sum_sigma,Fintype.sum_unique,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro y _
  rw [trace_extend,stopped_reduce J slots ref estimate value tol fuel reference space]

variable {F : NativeTargetHash.Family} {n : ℕ}
  (R' : E → Run (Option (Bits (F.width n))) (2^p) k r)

def live : Run (Fin W → Option (Bits (F.width n))) (2^p) k (1+(W*(l+r)+l)) :=
  changeLabel (liveAll pow fit L R') (PreKeyInstrument.priorSlots (F := F) (n := n) some)

theorem live_exact [NeZero W] (J' : Instrument (Option (Bits (F.width n))) d)
    (space : W ≤ slots) (e : Fin d ↪ Fin (2^p)) (hl : Exact e L.plan l (estimate ()))
    (hr : ∀ y, RecordMatch J' estimate value tol fuel y e (R' y))
    (B : (Fin W → Option (Bits (F.width n))) → Operator (2^p)) :
    (retainedLayout J' slots ref).extend (retainedLayout J' slots ref)
      ((eval (live (F := F) (n := n) pow fit L R').plan (1+(W*(l+r)+l)) [] B).submatrix e e) =
      ipull ((fresh J' slots ref estimate value tol fuel reference).liveStopped W)
        (fun z => (retainedLayout J' slots ref).extend (retainedLayout J' slots ref)
          ((B (PreKeyInstrument.priorSlots (F := F) (n := n) some z)).submatrix e e)) := by
  rw [live,eval_changeLabel]
  exact liveAll_exact J' slots ref estimate value tol fuel reference pow fit L R' space e hl hr
    (B ∘ PreKeyInstrument.priorSlots (F := F) (n := n) some)


end
end OwfCommit.RootCircuitRead
