import OwfCommit.Recording.RepairOperations.Local

/-! Finite measured schedules with fixed running time. Their semantics are
pulled back through the active embedding for arbitrary final observables. -/
namespace OwfCommit.TrialSubspace

open ClassicalInteraction Matrix MeasuredProgramPlan RepairOperation
open ResponseSamplerLocal (constant eval_constant bind eval_bind eval_map bounded_constant bounded_bind bounded_map)
open HeavySourceEstimate UniformEstimateRepair RecorderInstrument
open InstrumentComposition
open TrialDilation (forward init)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private OwfCommit.InstrumentComposition.paths OwfCommit.InstrumentComposition.pathIndex
  OwfCommit.InstrumentComposition.sum_paths OwfCommit.InstrumentComposition.amplitude
  from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.RecorderInstrument.follow OwfCommit.RecorderInstrument.keepLabel
  OwfCommit.RecorderInstrument.label from OwfCommit.Recording.RecorderInstrument

variable {d D k t s : ℕ} {X Y Z : Type}

/-- A measured schedule together with its depth and word budget. -/
structure Run (X : Type) (D k t : ℕ) where
  plan : Plan X D k
  bound : Bounded plan t

def idle (x : X) : Run X D k t := ⟨constant x, bounded_constant t x⟩

def changeLabel (P : Run X D k t) (f : X → Y) : Run Y D k t :=
  ⟨ResponseSamplerLocal.map P.plan f, bounded_map _ _ _ P.bound⟩

def seq (P : Run X D k t) (Q : X → Run Y D k s) : Run Y D k (t+s) :=
  ⟨bind P.plan t (fun x => (Q x).plan), bounded_bind _ _ _ P.bound (fun x => (Q x).bound)⟩

theorem eval_seq (P : Run X D k t) (Q : X → Run Y D k s) (E : Y → Operator D) :
    eval (seq P Q).plan (t+s) [] E =
      eval P.plan t [] (fun x => eval (Q x).plan s [] E) := eval_bind P.plan t (fun x => (Q x).plan) s E

theorem eval_changeLabel (P : Run X D k t) (f : X → Y) (E : Y → Operator D) :
    eval (changeLabel P f).plan t [] E = eval P.plan t [] (E ∘ f) := eval_map _ _ _ _ _

variable [Fintype X] [Fintype Y] [Fintype Z] (e : Fin d ↪ Fin D)

theorem pull_seq (I : Instrument X d) (J : X → Instrument Y d) (E : Y → Operator d) :
    ipull (thenBranch I J) E = ipull I (fun x => ipull (J x) E) := by
  unfold ipull
  change (∑ y, ∑ u : Fin (Fintype.card (OwfCommit.InstrumentComposition.paths I J y)),
    let p := (OwfCommit.InstrumentComposition.pathIndex I J y).symm u
    ((J p.1).kraus y p.2.2 * I.kraus p.1 p.2.1)ᴴ * E y *
      ((J p.1).kraus y p.2.2 * I.kraus p.1 p.2.1)) = _
  simp_rw [show ∀ y, _ = _ from fun y => OwfCommit.InstrumentComposition.sum_paths I J y (fun x j k =>
    ((J x).kraus y k * I.kraus x j)ᴴ * E y * ((J x).kraus y k * I.kraus x j))]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem pull_pure (x : X) (E : X → Operator d) :
    ipull (sample (PMF.pure x) d) E = E x := by
  simp only [ipull, sample, Fintype.sum_unique, OwfCommit.InstrumentComposition.amplitude]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ ne
    simp [PMF.pure_apply, ne]
  · simp

theorem seq_exact (P : Run X D k t) (Q : X → Run Y D k s)
    {I : Instrument X d} {J : X → Instrument Y d}
    (hP : Exact e P.plan t I) (hQ : ∀ x, Exact e (Q x).plan s (J x)) :
    Exact e (seq P Q).plan (t+s) (thenBranch I J) := by
  intro E
  rw [eval_seq, hP, pull_seq]
  exact congrArg (ipull I) (funext fun x => hQ x E)

theorem idle_exact (x : X) : Exact e (idle (D := D) (k := k) (t := t) x).plan t
    (sample (PMF.pure x) d) := by
  intro E
  rw [pull_pure]
  change (eval (constant x) t [] E).submatrix e e = _
  rw [eval_constant]

theorem change_exact (P : Run X D k t) (f : X → Y)
    {I : Instrument X d} (hP : Exact e P.plan t I) :
    Exact e (changeLabel P f).plan t (RecorderMarginals.readout I f) := by
  intro E
  rw [eval_changeLabel, hP, RecorderMarginals.readout, pull_seq]
  simp only [pull_pure, Function.comp_apply]

theorem follow_exact (P : Run X D k t) (Q : X → Run Y D k s) (f : X → Y → Z)
    {I : Instrument X d} {J : X → Instrument Y d}
    (hP : Exact e P.plan t I) (hQ : ∀ x, Exact e (Q x).plan s (J x)) :
    Exact e (seq P (fun x => changeLabel (Q x) (f x))).plan (t+s)
      (OwfCommit.RecorderInstrument.follow I J f) :=
  seq_exact e P _ (J := fun x => RecorderMarginals.readout (J x) (f x)) hP
    (fun x => change_exact e _ _ (hQ x))

/-- Read and retain the coarse label while the repair emits a trivial
result. The active trial is initially blank and is traced out at the end. -/
def RecordExact [DecidableEq Z] (J : Instrument X d) (read : Fin (localDim J) → Z)
    (repair : Z → Instrument Unit (localDim J))
    (a : Fin d ↪ Fin D) (P : Plan Z D k) (t : ℕ) : Prop :=
  ∀ E : Z → Operator D, (eval P t [] E).submatrix a a =
    compress J (∑ z, ∑ j,
      let K : Operator (localDim J) := (repair z).kraus () j *
        GroupedRepair.projector (forward J) read z
      Kᴴ * (show Operator (localDim J) from (localLayout J).extend (localLayout J)
        ((E z).submatrix a a)) * K)

end
end OwfCommit.TrialSubspace
