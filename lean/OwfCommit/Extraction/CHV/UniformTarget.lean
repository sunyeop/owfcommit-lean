import OwfCommit.Extraction.CHV.RelationGame
import OwfCommit.Extraction.CHV.TargetAverage
import OwfCommit.Extraction.CHV.NativeCHVCompiler

/-! The two CHV experiments for the selected native sender. Both use its
original joint opening oracle. Extraction starts from an independent uniform
binary target and tests only the witness actually returned at that target. -/
namespace OwfCommit.CHVUniformTarget
open InteractiveHashing NativeIHSource NativeSourcePair ProverInstruments
open OperationalPooledCHV PublicHashKey CHVPrefixExecution CHVRelationGame
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.CHVOutputOracle.Report from OwfCommit.Extraction.CHV.OutputOracle
open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts))

local notation "N₀" => X.recorder.circuit
local notation "P₀" => (OperationalPooledCHV.program X c j context)
local notation "Y₀" => Bits (TreeSourceExtraction.labelWidth n (d n))
local notation "S₀" => (CHVPrefixExecution.Schedule (normal := normal) c j context)

abbrev BinaryQueries := Fin contexts → Y₀ → Pick X → Coord X →
  HeavyParentInstrument.Program (Option (CHVQueryStrategy.Stop X)) (N₀).memory

private abbrev Raw := OwfCommit.CHVOutputOracle.Report (contexts := contexts) X
private abbrev Key := (S₀).Context

variable (K : BinaryQueries (contexts := contexts) X)

/-- Only the public target image of the sampled seed and tag is supplied
to the prefix, even when they are available to the experiment itself. -/
def adapt : CHVQueryStrategy.StoppedQueries X c j context := fun v =>
  K v.1 (CHVPrefixExecution.target (b := b) c j context v)

/-- Original sender output after the chosen pre-tail strategy and the
actual honest tail. Keep abort probability at every stage. -/
def outputLaw (θ : Fin contexts) (y : Y₀) : PMF (Option (Raw (contexts := contexts) X)) :=
  ((CHVSourceInput.selectedProgram X c j).run (N₀).initial).bind fun
    | (some (pick,some (t,ctrl,memory)),ρ) =>
      ((K θ y pick (t,ctrl)).run ρ).bind fun out =>
        CHVJointOracle.labels (CHVQueryStrategy.pairedAtStop X c j context
          (θ,pick) memory out.1) out.2
    | _ => PMF.pure none

def returned (θ : Fin contexts) (y : Y₀) :=
  (outputLaw X c j context K θ y).map fun r => extract y (encode (P₀).index r)

def test (θ : Fin contexts) (y : Y₀) : PMF Bool :=
  (returned X c j context K θ y).map fun result => result.any (relation P₀ y)

/-- Honest two-witness CHV probability for the same relation. -/
def honest : ℝ :=
  ((((CHVHonestExecution.law X c j context).map (encode (P₀).index)).map
    (wins (relation P₀))) true).toReal

theorem honest_eq : honest X c j context = CHVHonestExecution.score X c j context := by
  rw [honest,CHVHonestExecution.score,PMF.map_comp]
  simp only [Function.comp_def,wins_encode]

theorem test_eq (v : Key (normal := normal) c j context) :
    test X c j context K v.1 (CHVPrefixExecution.target (b := b) c j context v) =
      CHVQueryStrategy.stoppedObservation X c j context (adapt X c j context K) v := by
  unfold test returned outputLaw CHVQueryStrategy.stoppedObservation
  rw [PMF.map_comp,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext o
  rcases o with ⟨_ | ⟨pick,_ | ⟨t,ctrl,memory⟩⟩,ρ⟩
  · simp [PMF.pure_map,Function.comp_def,encode,extract]
  · simp [PMF.pure_map,Function.comp_def,encode,extract]
  · rw [PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext out
    unfold CHVQueryStrategy.observedAtStop
    apply congrArg (fun score => PMF.map score _)
    funext r
    exact extract_encode (P₀).index _ (CHVPrefixExecution.good X c j context) r

/-- Sample public context and binary target independently. -/
def successProbability : ℝ :=
  ((context.bind fun θ => (PMF.uniformOfFintype Y₀).bind (test X c j context K θ)) true).toReal

theorem successProbability_eq :
    successProbability X c j context K = ∑ v, (S₀).weight v *
      ((CHVQueryStrategy.stoppedObservation X c j context (adapt X c j context K) v) true).toReal := by
  simp_rw [← test_eq]
  symm
  apply CHVTargetAverage.average
  intro i
  exact TreeSourceExtraction.target_law (OwfCommit.OperationalPooledCHV.contextCut
    (normal := normal) c j) context (f n) ((ProtocolGrid.normal_iff I.wire f n).mp normal)
    (TreeSourceExtraction.fingerprints (d n) b) (Equiv.refl _) i

/-- Specialize the quantitative uniform-target bound to the native
inversion endpoint, without a hypothesis about its weighted seed schedule. -/
def endpoint (C : ℕ+) (ε : ℝ)
    (bound : 0 < ε → ε < honest X c j context →
      ε^2 / OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) C ≤
        successProbability X c j context K) : NativeCHVCompiler.Endpoint X C ε c j where
  contexts := contexts
  context := context
  rewind := adapt X c j context K
  success := by
    intro pos above
    rw [← successProbability_eq]
    exact bound pos ((honest_eq X c j context).symm ▸ above)

end
end OwfCommit.CHVUniformTarget
