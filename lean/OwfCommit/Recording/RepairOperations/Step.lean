import OwfCommit.Recording.RepairOperations.Slot
import OwfCommit.Recording.RepairOperations.Assembly

/-! The early exit and the successful and unsuccessful repair results
are handled separately. The full continuation can depend on every log. -/
namespace OwfCommit.RepairOperation

open Matrix ClassicalInteraction HeavyHistoryWorkspace RetainedWorkspace
open SourceStopExecution SourceStopExecution.Recorder SourceInstrument
open MeasuredProgramPlan ResponseSamplerLocal
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.SourceInstrument.cycle OwfCommit.SourceInstrument.cycleNext
  OwfCommit.SourceInstrument.raw OwfCommit.SourceInstrument.continues
  OwfCommit.SourceInstrument.cycleTail from OwfCommit.Extraction.SourceInstrument

variable {X : Type} [Fintype X] {d D k : ℕ} {J : Instrument X d} {W r : ℕ} [NeZero W]
variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  {S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image}
  {I : Instrument (Option (Fin estimates)) d}
  {encode : Operator D →ₗ[ℂ] Operator d} {P : Steps padded estimates seeds D k}
  [Nonempty (Fin seeds)]
local notation "R" => RawSource.withoutHeavy (cyclic J W r S I)
local notation "Cyc" => CycleLabel estimates seeds indices fingerprints

omit [NeZero W] [Nonempty (Fin seeds)] in
theorem restrict_encoded_draw {Y : Type} [Fintype Y] [Nonempty Y]
    {Q : Plan Y D k} {t : ℕ} (ok : Draw (Function.Embedding.refl _) Q t)
    {used : ℕ} {E : Y → Operator (dim J W r)} {F : Y → Operator D}
    (h : ∀ a, Restricts J W r used (E a) (encode (F a))) :
    Restricts J W r used (∑ a, ((PMF.uniformOfFintype Y) a).toReal • E a)
      (encode (eval Q t [] F)) := by
  have full : eval Q t [] F = ipull (InstrumentComposition.sample (PMF.uniformOfFintype Y) D) F :=
    ok F
  rw [full, ipull_sample, map_sum]
  apply restrict_sum
  intro y
  have scal (a : ℝ) : encode (a • F y) = a • encode (F y) :=
    (encode.restrictScalars ℝ).map_smul a (F y)
  rw [scal]
  exact (h y).smul _

structure Valid (J : Instrument X d)
    (S : Operations sites padded (localDim J) estimates seeds indices fingerprints Image)
    (I : Instrument (Option (Fin estimates)) d)
    (encode : Operator D →ₗ[ℂ] Operator d) (P : Steps padded estimates seeds D k) : Prop where
  estimate : ∀ E, encode (eval P.estimate P.estimateTime [] E) = ipull I (fun y => encode (E y))
  seed : Draw (Function.Embedding.refl _) P.seed P.seedTime
  operation : ∀ a c g E, encode (eval (P.operation a c g) P.operationTime [] E) =
    localPull J (S.read c g) (S.repair a c g) (fun b => encode (E b))

theorem Valid.cycle (H : Valid J S I encode P) (c : Fin padded)
    {used : ℕ} (fits : used < W) (E : Cyc → Operator (dim J W r)) (F : Bool → Operator D)
    (h : ∀ y, Restricts J W r (used+1) (E y)
      (encode (F (OwfCommit.SourceInstrument.continues
        (OwfCommit.SourceInstrument.raw y))))) :
    Restricts J W r used (ipull (OwfCommit.SourceInstrument.cycle R true c) E)
      (encode (eval (P.step c) P.cost [] F)) := by
  rw [Steps.step, Steps.cost, eval_bind, H.estimate _, OwfCommit.SourceInstrument.cycle,
    ite_eq_left rfl, ipull_keep]
  apply restrict_estimate
  intro a
  cases a with
  | none =>
    simp only [OwfCommit.SourceInstrument.cycleNext,ipull_pure,eval_constant]
    exact (h (none,none)).mono (Nat.le_succ _)
  | some a =>
    simp only [OwfCommit.SourceInstrument.cycleNext,ipull_readout,ipull_tail,eval_bind]
    apply restrict_encoded_draw H.seed
    intro g
    rw [H.operation a c g _]
    apply restrict_seed J W r S I _ _ _ fits
    intro z b
    exact h (some a,some (g,z,b))

end
end OwfCommit.RepairOperation
