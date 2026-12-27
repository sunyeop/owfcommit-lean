import OwfCommit.Binding.Ordered.OrderedRecorder
import OwfCommit.Recording.RecorderFirstOccurrence

/-! A fresh trial of the actual stopped root plan. Its normalized posterior
is used only after sampling the original Born weight of the stop. -/
namespace OwfCommit.OrderedMissing

open ClassicalInteraction Matrix ProverInstruments RecorderInstrument SourceRootReadout SourceStopExecution
open PreKeyInstrument TwoPhaseCommitment NativeSenderOpening OrderedRecorder RecorderFirstOccurrence
open scoped Classical ComplexOrder ENNReal
noncomputable section

variable {Ω E A : Type} [Fintype Ω] [Fintype E] [Fintype A] {d : ℕ}
  (P : Plan Ω E A d) (W : ℕ) [NeZero W] (ρ : State d)

abbrev FreshDraw := (StoppedOutcome Ω E A W × State d) × Option A

/-- Sample the physical stopped recorder, then a fresh independent call to
its own trial selected by the measured root label. -/
def stoppedWithFresh : PMF (FreshDraw (Ω := Ω) (E := E) (A := A) (d := d) W) :=
  (measured (P.liveStopped W) ρ).bind fun z =>
    (Quantum.law (P.trial z.1.1) z.2).map fun a => (z,a)

/-- Erasing the fresh result gives exactly the stopped physical operation. -/
theorem stoppedWithFresh_stop : (stoppedWithFresh P W ρ).map Prod.fst = measured (P.liveStopped W) ρ := by
  rw [stoppedWithFresh,PMF.map_bind]
  simp only [PMF.map_comp]
  have const (z : StoppedOutcome Ω E A W × State d) :
      Prod.fst ∘ (fun a : Option A => (z,a)) = Function.const _ z := rfl
  simp only [const,PMF.map_const,PMF.bind_pure]

private theorem law_weight {X : Type} [Fintype X] (I : Instrument X d) (s : State d) (x : X) :
    (Quantum.law I s x).toReal = (branchOperator I x s.density).trace.re := by
  have pos : (branchOperator I x s.density).PosSemidef :=
    Matrix.posSemidef_sum _ fun j _ => s.positive.mul_mul_conjTranspose_same (I.kraus x j)
  rw [Quantum.law_apply]
  exact ENNReal.toReal_ofReal (Complex.nonneg_iff.mp pos.trace_nonneg).1

private theorem branchOperator_smul {X : Type} [Fintype X] (I : Instrument X d) (x : X) (c : ℝ) (B : Operator d) :
    branchOperator I x (c • B) = c • branchOperator I x B := by
  simp [branchOperator,Finset.smul_sum]

private theorem reference_trace (B : Operator d) : (unitReference B).trace = B.trace := by
  simp only [unitReference,Matrix.trace,Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type,Fintype.sum_unique]

private theorem trial_weight (z : StoppedOutcome Ω E A W) (a : Option A) :
    (Quantum.law (P.liveStopped W) ρ z).toReal *
      (Quantum.law (P.trial z.1) (Quantum.posterior (P.liveStopped W) ρ z) a).toReal =
      ((P.trial z.1).branch a ((P.liveStopped W).branch z (unitReference ρ.density))).trace.re := by
  let c := (Quantum.law (P.liveStopped W) ρ z).toReal
  let post := Quantum.posterior (P.liveStopped W) ρ z
  let I := P.trial z.1
  have weighted : c • post.density = branchOperator (P.liveStopped W) z ρ.density :=
    Quantum.posterior_weight (P.liveStopped W) ρ z
  rw [law_weight I post,unitReference_branch,unitReference_branch,reference_trace,← weighted,branchOperator_smul,
    Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem test_weight (event : StoppedOutcome Ω E A W → Option A → Prop) :
    (((stoppedWithFresh P W ρ).map fun o => decide (event o.1.1 o.2)) true).toReal =
      ∑ z : StoppedOutcome Ω E A W, ∑ a : Option A, if event z a then
        ((P.trial z.1).branch a ((P.liveStopped W).branch z (unitReference ρ.density))).trace.re else 0 := by
  simp only [stoppedWithFresh,measured,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [ENNReal.toReal_mul,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases hit : event z a
      · simpa only [hit,decide_true,ite_true] using trial_weight P W ρ z a
      · simp [hit]
    · intro a _
      split <;> simp [PMF.apply_ne_top]
  · exact fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private def coarseMissing (z : StoppedOutcome Ω E A W) (a : Option A) : Prop :=
  missing z.2.1.val (z.2.2.1,z.2.2.2,a)

/-- The whole paired PMF counts the same coarse missing event as the
unconditional live-probe instrument. In particular the stop probability
multiplies the trial probability on its normalized conditional state. -/
theorem coarse_mass :
    (((stoppedWithFresh P W ρ).map fun o => decide (coarseMissing W o.1.1 o.2)) true).toReal =
      liveMissing P W (unitReference ρ.density) := by
  rw [test_weight,liveMissing_after_stop]
  simp only [coarseMissing,Fintype.sum_sigma,Fintype.sum_prod_type]
  rfl

section Decode
variable {F : NativeTargetHash.Family} {n : ℕ} (decode : A → Option (Bits (F.width n)))

/-- A decoded trial word must exist and occupy no previously saved slot. -/
def absent (slots : RecordedRun.Slots F n W) (a : Option A) : Prop :=
  ∃ word, a.bind decode = some word ∧ ∀ l, slots l ≠ some word

omit [Fintype Ω] [Fintype E] [Fintype A] [NeZero W] in
private theorem absent_raw {z : StoppedOutcome Ω E A W} {a : Option A}
    (h : absent W decode (priorSlots decode z) a) : coarseMissing W z a := by
  obtain ⟨word,ha,none⟩ := h
  cases a with
  | none => cases ha
  | some raw =>
    refine ⟨raw,rfl,?_⟩
    intro present
    obtain ⟨j,inside,found⟩ := List.mem_iff_getElem.mp present
    have below : j < W := inside.trans_le ((History.candidates_length_le _ z.2.2.1).trans z.2.1.isLt.le)
    let l : Fin W := ⟨j,below⟩
    have lookup : (History.candidates z.2.1.val z.2.2.1)[l.val]? = some raw :=
      List.getElem?_eq_some_iff.mpr ⟨inside,found⟩
    apply none l
    simpa only [priorSlots,lookup] using ha

/-- Decoding may merge distinct raw labels. A decoded word absent from the
saved slots still implies that the raw trial label is missing. -/
theorem decoded_mass :
    (((stoppedWithFresh P W ρ).map fun o => decide (absent W decode (priorSlots decode o.1.1) o.2)) true).toReal ≤
      liveMissing P W (unitReference ρ.density) := by
  rw [← coarse_mass P W ρ]
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply,PMF.map_apply]
  apply ENNReal.tsum_le_tsum
  intro o
  by_cases h : absent W decode (priorSlots decode o.1.1) o.2
  · simp [h,absent_raw W decode h]
  · simp [h]

theorem decoded_mass_virtual :
    (((stoppedWithFresh P W ρ).map fun o => decide (absent W decode (priorSlots decode o.1.1) o.2)) true).toReal ≤
      RecordingCoverage.uniformStopMass
        (fun z : Σ _ : Ω, History E A W => ((P.virtual W).branch z (unitReference ρ.density)).trace.re)
        (fun z j => RecordingCoverage.Fresh (historyTrial W z.2) j) :=
  (decoded_mass P W ρ decode).trans_eq (liveMissing_eq_virtual P W (unitReference ρ.density))

end Decode

section Ordered

variable {F : NativeTargetHash.Family} {C : Circuit} (T : TwoPhaseCommitment.Schedule) (n : ℕ) {U : Type}
  (root : Fin (T.copies.count n) → Transcript → Message → C.Control → U → Plan Ω E A C.memory)
  (decode : A → Option (Bits (F.width n))) (i : Fin (T.copies.count n))
  (m : PostMaskCut.Masked C (Memory F T n W U))

private abbrev actualPlan := root i m.transcript m.packet m.control (m.memory.sources i)

private def saved (z : StoppedOutcome Ω E A W × State C.memory) :
    Memory F T n W U × SenderPreKey.Private C :=
  ({m.memory with lists := Function.update m.memory.lists i (priorSlots decode z.1)},m.control,z.2)

/-- Couple the physical ordered root operation to its own fresh trial.
The private root label selects the trial and the actual saved list is kept. -/
def rootWithFresh : PMF ((Memory F T n W U × SenderPreKey.Private C) × Option A) :=
  (stoppedWithFresh (actualPlan W T n root i m) W m.state).map fun o =>
    (saved W T n decode i m o.1,o.2)

/-- The first marginal is exactly the physical post-mask operation, with
its original posterior and list. -/
theorem rootWithFresh_rootOperation :
    (rootWithFresh W T n root decode i m).map Prod.fst = rootOperation T n root decode i m := by
  unfold rootWithFresh
  rw [PMF.map_comp]
  change (stoppedWithFresh (actualPlan W T n root i m) W m.state).map
    (saved W T n decode i m ∘ Prod.fst) = _
  rw [← PMF.map_comp,stoppedWithFresh_stop]
  rfl

def rootMissing : PMF Bool :=
  (rootWithFresh W T n root decode i m).map fun o => decide (absent W decode (o.1.1.lists i) o.2)

/-- The event uses the selected copy's actual saved slots. Decode need not
be injective, and no conditional probability of being missing is used. -/
theorem rootMissing_le : (rootMissing W T n root decode i m true).toReal ≤
    liveMissing (actualPlan W T n root i m) W (unitReference m.state.density) := by
  rw [rootMissing,rootWithFresh,PMF.map_comp]
  have same : (fun o : FreshDraw (Ω := Ω) (E := E) (A := A) (d := C.memory) W =>
      decide (absent W decode ((saved W T n decode i m o.1).1.lists i) o.2)) =
      fun o => decide (absent W decode (priorSlots decode o.1.1) o.2) := by
    funext o
    simp [saved]
  change (((stoppedWithFresh (actualPlan W T n root i m) W m.state).map
    (fun o => decide (absent W decode ((saved W T n decode i m o.1).1.lists i) o.2))) true).toReal ≤ _
  rw [same]
  exact decoded_mass _ W m.state decode

/-- Transport the same bound to the virtual first-occurrence expression. -/
theorem rootMissing_virtual : (rootMissing W T n root decode i m true).toReal ≤
    RecordingCoverage.uniformStopMass
      (fun z : Σ _ : Ω, History E A W =>
        (((actualPlan W T n root i m).virtual W).branch z (unitReference m.state.density)).trace.re)
      (fun z j => RecordingCoverage.Fresh (historyTrial W z.2) j) :=
  (rootMissing_le W T n root decode i m).trans_eq (liveMissing_eq_virtual _ W _)

end Ordered
end
end OwfCommit.OrderedMissing
