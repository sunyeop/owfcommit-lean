import OwfCommit.Extraction.CHV.PhysicalCHVPreparation
import OwfCommit.Extraction.CHV.ObservedGate
import OwfCommit.Extraction.CHV.FreshWitness
import OwfCommit.Extraction.CHV.ReadStability

/-! Compare the original CHV observation with the modified witness read at
the output of one prefix isometry. All abort coordinates stay in the physical
state. The witness is measured with the seed drawn for its own opening. -/
namespace OwfCommit.CHVRetainedCall

open NativeSourceInversion TerminalWitness TreeSourceExtraction PhysicalCHVPreparation
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false

variable {n d contexts range : ℕ}
    (cut : Fin contexts → Fin n) (law : PMF (Fin contexts)) (f : Bits n → Bits d)
    (normal : ThresholdParameters.output n 0 < n) (F : Fingerprints d range)
local notation "schedule₀" => TreeSourceExtraction.schedule (d := d) cut law
local notation "Wire" => WireBranch cut law f normal F (Equiv.refl (Fin F.experiment.seeds))

/-- Code for one target. The domain is the selected sender's input. -/
structure Call (v : (schedule₀).Context) (A : Type) [Fintype A] where
  histories : ℕ
  aborts : ℕ
  wire : Fin histories → Wire v
  evolve : State A →ₗᵢ[ℂ] State (WireInput wire (Fin aborts))

variable {cut law f normal F}
variable {A : Type} [Fintype A]
variable {v : (TreeSourceExtraction.schedule (d := d) cut law).Context}
variable (K : Call cut law f normal F v A) (input : State A) (unit : ‖input‖ = 1)
local notation "code₀" => fun j => wireCode (K.wire j)
local notation "ψ" => (K.evolve input)
local notation "unit₀" => ((K.evolve.norm_map input).trans unit)

abbrev data := decoded code₀ ψ unit₀

abbrev Products := ∀ j, CHVFreshWitness.ProductRead
  ((data K input unit).terminal.branch j) ((data K input unit).decode j) (CHVFreshWitness.seedVector F.experiment.seedMass)

theorem fresh (P : Products K input unit) (x g) :
    (data K input unit).mass (x,g) =
      F.experiment.seedMass g * ∑ u, (data K input unit).mass (x,u) := by
  have norm : (∑ u, ‖CHVFreshWitness.seedVector F.experiment.seedMass u‖^2) = 1 := by
    simp only [CHVFreshWitness.seedVector_mass _ F.experiment.nonneg]; exact F.experiment.normalized
  simpa only [CHVFreshWitness.seedVector_mass _ F.experiment.nonneg] using CHVFreshWitness.decoded_fresh (data K input unit) (CHVFreshWitness.seedVector F.experiment.seedMass) norm P x g

def readout (P : Products K input unit) :=
  targetReadout K.wire ψ unit₀ (fresh K input unit P)

/-- Score the original terminal measurement directly on each live
amplitude; earlier aborts have zero contribution. -/
def original : ℝ := ∑ j, eventMass (CHVObservedGate.accepts ((data K input unit).terminal.branch j))
  (CHVObservedGate.gate ((data K input unit).terminal.branch j) (project code₀ ψ j))

theorem original_eq : original K input unit = (data K input unit).terminal.originalMass :=
  CHVObservedGate.success_eq (data K input unit) (prepared code₀ ψ unit₀)

open private OwfCommit.SourceTerminalBranch.restrictedRecord OwfCommit.SourceTerminalBranch.acceptsLast
  from OwfCommit.Extraction.SourceExtraction

private theorem unrestricted (b : SourceTerminalBranch) : b.witness = b.restricted (fun _ => True) := by
  unfold SourceTerminalBranch.witness modifiedSuccess SourceTerminalBranch.restricted
  apply Finset.sum_congr rfl
  intro r _
  simp only [modifiedBranch, OwfCommit.SourceTerminalBranch.restrictedRecord,
    OwfCommit.SourceTerminalBranch.acceptsLast, and_true]

/-- Every original observed success is covered in probability by a physically
returned, fully decoded witness with positive fingerprint. Abort contributes zero. -/
theorem original_le_returned (P : Products K input unit) :
    original K input unit ≤
      ∑ w : Bits n × Fin F.experiment.seeds,
        if F.positive ((schedule₀).heavy f v.1) (fun y => (schedule₀).label v.1 v.2.1 y = v.2.2) (f w.1) w.2
        then (retainedRun (data K input unit) ψ (some w)).toReal else 0 := by
  let D := data K input unit
  rw [original_eq]
  apply D.terminal.originalMass_le_witnessMass.trans_eq
  change (∑ j, (D.terminal.branch j).weight * (D.terminal.branch j).witness) = _
  simp_rw [unrestricted]
  simp only [returned_atom]
  apply D.restricted_eq_score (fun _ _ => True) _
  intro j w pos
  have hw := (readout K input unit P).good j w pos
  dsimp only [readout, targetReadout] at hw
  dsimp only [D]
  simpa only [and_true] using hw

def run : PMF (Option (Bits n)) :=
  (retainedRun (data K input unit) ψ).map (Option.map Prod.fst)

open private OwfCommit.CHVReadStability.proceed_map from OwfCommit.Extraction.CHV.ReadStability

theorem run_law (P : Products K input unit) :
    run K input unit =
    finishLaw (readout K input unit P).preimageMass (readout K input unit P).preimageMass_nonneg
      (readout K input unit P).preimageMass_total := by
  have law := target_output_law K.wire ψ unit₀ (fresh K input unit P)
  rwa [OwfCommit.CHVReadStability.proceed_map] at law

/-- Both circuit errors are evaluated on the true prefix input. -/
structure Synthesis where
  evolve : State A →ₗᵢ[ℂ] State (WireInput K.wire (Fin K.aborts))
  terminal : State (WireInput K.wire (Fin K.aborts)) →ₗᵢ[ℂ] State (Output (data K input unit) (Fin K.aborts))

variable (G : Synthesis K input unit)

def actual : PMF (Option (Bits n)) :=
  (CHVTerminalRead.basis (G.terminal (G.evolve input)) (decodeOutput (data K input unit))).map (Option.map Prod.fst)

def error := 2*(‖ψ-(G.evolve input)‖ + ‖retainedGate (data K input unit) (G.evolve input) - G.terminal (G.evolve input)‖)

theorem close : ApproximateInverter.Close (run K input unit) (actual K input unit G) (error K input unit G) := by
  apply ApproximateInverter.readout
  intro test
  exact CHVReadStability.basis_isometry_event (retainedGate (data K input unit)) G.terminal
    (decodeOutput (data K input unit)) test ψ (G.evolve input) unit₀ ((G.evolve.norm_map input).trans unit)

end
end OwfCommit.CHVRetainedCall
