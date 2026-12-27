import OwfCommit.Extraction.CHV.WireOracle
import OwfCommit.Extraction.CHV.JointOracle

/-! All parts of the honest selected-source comparison experiment use their
physical finite instruments, from preparation to the original coarse and
full opening records. -/
namespace OwfCommit.CHVHonestExecution

open ClassicalInteraction InteractiveHashing NativeSenderOpening ProverInstruments
open PublicHashKey OperationalPooledCHV NativeIHSource PrivateStopping
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut
open private OwfCommit.CHVWireOracle.tagResult from OwfCommit.Extraction.CHV.WireOracle
open private OwfCommit.NativeIHLocalReplay.attach from OwfCommit.Extraction.NativeIHLocalReplay

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f N₀ n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "P₀" => (OperationalPooledCHV.program X c j context)
local notation "rounds₀" => (TreeSourceExtraction.pivots n (d n))
local notation "width₀" => (ThresholdParameters.output n 0)
local notation "seeds₀" => (2 ^ TreeSourceExtraction.fingerprintBits (d n) b)

local instance : Nonempty (Fin seeds₀) := ⟨⟨0,by positivity⟩⟩
local instance : Nonempty (Fin (TreeSourceExtraction.fingerprints (d n) b).experiment.seeds) :=
  ⟨⟨0,by change 0 < seeds₀; positivity⟩⟩

private abbrev Input :=
  Option ((P₀).Control × (PublicTranscript rounds₀ width₀ × Row D₀))

private abbrev Report :=
  NativePairReadout.Readouts (Θ := Fin contexts) (m := rounds₀) (k := width₀) (d := (N₀).memory)
    (seeds := seeds₀) (indices := ProtectedMiss.indicesAt n) (fingerprints := 2^b)

private def afterRows : Input X c j context → PMF (Option (Report (contexts := contexts) X))
  | none => PMF.pure none
  | some (ctrl,τ,p) =>
    (((CHVWireOracle.completeProgram X c j ctrl.1 ctrl.2 (p.transcript,p.control)).run p.state).map
      (fun z => (HeavyParentInstrument.restore D₀ p.memory z).map
        (CHVWireOracle.ready X c j context ctrl.1 ctrl.2 τ))).bind fun
      | none => PMF.pure none
      | some B => CHVJointOracle.labels (CHVJointOracle.readyProgram P₀ ctrl τ B) B.start.state

private def runAt (θ : Fin contexts) : PMF (Option (Report (contexts := contexts) X)) :=
  let P := CHVWireOracle.afterPreparation X c j rounds₀ width₀
  ((CHVSourceInput.preparedRead P (N₀).initial).map (OwfCommit.CHVWireOracle.tagResult X c θ)).bind
    (afterRows X c j context)

private theorem runAt_law (θ : Fin contexts) :
    runAt X c j context θ = ((P₀).beforeIHAt θ).bind (CHVJointOracle.afterHonest P₀) := by
  dsimp only [runAt]
  rw [CHVSourceInput.preparedRead_run,CHVWireOracle.afterPreparation_law X c j context θ,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext initial
  rcases initial with _ | ⟨ctrl,p⟩
  · simp [afterRows,CHVJointOracle.afterHonest,PMF.pure_bind]
  · rw [CHVJointOracle.afterHonest, NativeIHLocalReplay.controlled_run, PMF.bind_map, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨τ,s⟩
    · rfl
    · simp only [Function.comp_apply,OwfCommit.NativeIHLocalReplay.attach,Option.map_some]
      rw [afterRows,CHVWireOracle.complete_law]
      apply congrArg (PMF.bind _)
      funext B
      cases B <;> rfl

/-- The honest physical pair measurement averages over the original public
context draw, with every prefix and terminal abort included. -/
def law : PMF (Option (Report (contexts := contexts) X)) := context.bind (runAt X c j context)

theorem law_eq :
    law X c j context = ((P₀).beforeIH context).bind (CHVJointOracle.afterHonest P₀) := by
  unfold law NativeIHSource.Program.beforeIH
  rw [PMF.bind_bind]
  exact congrArg (PMF.bind context) (funext (runAt_law X c j context))

/-- Probability of both verified positive openings with distinct labels in
the measured native honest execution. -/
def score : ℝ := (((law X c j context).map (P₀).openingScore) true).toReal

theorem score_eq : score X c j context = (P₀).pairMass context := by
  rw [score,law_eq, CHVJointOracle.pairMass_eq P₀ context]

end
end OwfCommit.CHVHonestExecution
