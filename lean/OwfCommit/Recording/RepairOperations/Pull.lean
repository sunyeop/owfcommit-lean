import OwfCommit.Recording.RepairOperations.Local
import OwfCommit.Extraction.SourceInstrument

/-! Heisenberg identities for the source recorder. All classical results
remain available in the continuation when the identities are applied. -/
namespace OwfCommit.RepairOperation
open ClassicalInteraction InstrumentComposition Matrix ProverInstruments RecorderInstrument
open RecorderMarginals SourceRootReadout SourceStopExecution SourceStopExecution.Recorder
open SourceInstrument
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.InstrumentComposition.sum_paths OwfCommit.InstrumentComposition.amplitude
  OwfCommit.InstrumentComposition.amplitude_sq from OwfCommit.Quantum.InstrumentComposition
open private OwfCommit.SourceInstrument.gateBefore OwfCommit.SourceInstrument.cycleTail
  from OwfCommit.Extraction.SourceInstrument
open private OwfCommit.GroupedRepair.select from OwfCommit.Recording.GroupedRepair

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ}
theorem ipull_then (I : Instrument X d) (J : X → Instrument Y d) (E : Y → Operator d) :
    ipull (thenBranch I J) E = ipull I (fun x => ipull (J x) E) := by
  have step (y : Y) :
      (∑ j, ((thenBranch I J).kraus y j)ᴴ * E y * (thenBranch I J).kraus y j) =
        ∑ x, ∑ i, ∑ j, ((J x).kraus y j * I.kraus x i)ᴴ * E y * ((J x).kraus y j * I.kraus x i) :=
    OwfCommit.InstrumentComposition.sum_paths I J y
      (fun x i j => ((J x).kraus y j * I.kraus x i)ᴴ * E y * ((J x).kraus y j * I.kraus x i))
  simp only [ipull,step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem ipull_sample (μ : PMF X) (E : X → Operator d) :
    ipull (sample μ d) E = ∑ x, (μ x).toReal • E x := by
  unfold ipull
  apply Finset.sum_congr rfl
  intro x _
  change (∑ _ : Fin 1, let K := OwfCommit.InstrumentComposition.amplitude (μ x).toReal • (1 : Operator d)
    Kᴴ * E x * K) = _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [mul_comm (OwfCommit.InstrumentComposition.amplitude _), OwfCommit.InstrumentComposition.amplitude_sq _ ENNReal.toReal_nonneg]
  ext i j : 1
  exact Complex.real_smul.symm

theorem ipull_pure (x : X) (E : X → Operator d) : ipull (sample (PMF.pure x) d) E = E x := by
  rw [ipull_sample, Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  · intro y _ ne
    simp [PMF.pure_apply,ne]

theorem ipull_readout (I : Instrument X d) (f : X → Y) (E : Y → Operator d) :
    ipull (readout I f) E = ipull I (fun x => E (f x)) := by
  simp only [readout,ipull_then,ipull_pure]

theorem ipull_keep (I : Instrument X d) (J : X → Instrument Y d) (E : X × Y → Operator d) :
    ipull (keepThen I J) E = ipull I (fun x => ipull (J x) (fun y => E (x,y))) := by
  simp only [keepThen,ipull_then,ipull_readout]

theorem ipull_gate (I : Instrument Unit d) (J : Instrument Y d) (E : Y → Operator d) :
    ipull (OwfCommit.SourceInstrument.gateBefore I J) E = ipull I (fun _ => ipull J E) := by
  rw [OwfCommit.SourceInstrument.gateBefore,ipull_readout,ipull_keep]

theorem ipull_apply (U : unitaryGroup (Fin d) ℂ) (E : Unit → Operator d) :
    ipull (applyGate U) E = (U : Operator d)ᴴ * E () * (U : Operator d) := by
  change (∑ a : Unit, ∑ _ : Fin 1, (U : Operator d)ᴴ * E a * (U : Operator d)) = _
  rw [Fintype.sum_unique,Fintype.sum_unique]

theorem ipull_reverse (U : unitaryGroup (Fin d) ℂ) (E : Unit → Operator d) :
    ipull (reverseGate U) E = (U : Operator d) * E () * (U : Operator d)ᴴ := by
  change (∑ a : Unit, ∑ _ : Fin 1, ((U : Operator d)ᴴ)ᴴ * E a * (U : Operator d)ᴴ) = _
  rw [Fintype.sum_unique,Fintype.sum_unique,Matrix.conjTranspose_conjTranspose]

theorem ipull_measure [DecidableEq Y] (read : Fin d → Y) (E : Y → Operator d) :
    ipull (Quantum.measure read) E = ∑ y,
      (OwfCommit.GroupedRepair.select read y)ᴴ * E y * OwfCommit.GroupedRepair.select read y := by
  unfold ipull
  apply Finset.sum_congr rfl
  intro y _
  exact Fintype.sum_unique (fun _ : Fin 1 =>
    (OwfCommit.GroupedRepair.select read y)ᴴ * E y * OwfCommit.GroupedRepair.select read y)

variable {sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)
  [Nonempty (Fin seeds)]

def seedPull (c : Fin padded) (e : Fin estimates) (g : Fin seeds)
    (E : Record indices fingerprints → Bool → Operator d) : Operator d :=
  ∑ z, ∑ b, ∑ j,
    let K := (R.repair e c g z).kraus b j * GroupedRepair.projector R.lookahead (R.read c g) z
    Kᴴ * E z b * K

theorem ipull_tail (c : Fin padded) (e : Fin estimates)
    (E : CycleSuffix seeds indices fingerprints → Operator d) :
    ipull (OwfCommit.SourceInstrument.cycleTail R c e) E =
      ∑ g, ((PMF.uniformOfFintype (Fin seeds)) g).toReal •
        seedPull R c e g (fun z b => E (g,z,b)) := by
  simp only [OwfCommit.SourceInstrument.cycleTail, ipull_gate, ipull_apply,
    ipull_keep, ipull_sample, ipull_measure, ipull_reverse]
  simp only [seedPull, ipull, GroupedRepair.projector, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end
end OwfCommit.RepairOperation
