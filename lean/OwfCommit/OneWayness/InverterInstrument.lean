import OwfCommit.Extraction.CHV.StrategyCoins
import OwfCommit.OneWayness.PrecisionInverter

/-! An instrument for the actual OWF challenge. It samples a public
context and a fair seed, computes the challenge's tag, runs the native
prefix and checked joint oracle, then forgets the fingerprint register. -/
namespace OwfCommit.InverterInstrument
open OperationalPooledCHV PublicHashKey CHVPrefixExecution
open HeavyParentInstrument CHVJointOracle ProverInstruments
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open private OwfCommit.CHVJointOracle.labels_continue OwfCommit.CHVJointOracle.labels_report
  OwfCommit.CHVJointOracle.labels_pure from OwfCommit.Extraction.CHV.JointOracle

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (context : PMF (Fin contexts)) (K : Queries X c j context)
local notation "N₀" => X.recorder.circuit
local notation "S₀" => (Schedule (normal := normal) c j context)
local notation "fp" => (TreeSourceExtraction.fingerprints (d n) b)
private abbrev Key := (S₀).Context

def terminal (v : Key (normal := normal) c j context) :
    Option (Frame X c) → Program (Option (Bits n × Fin (fp).experiment.seeds)) (N₀).memory
  | none => Program.pure none _
  | some (pick,mem,τ,q) => CHVDecodedOracle.program X c j context v pick τ mem (some q)

def atTag (v : Key (normal := normal) c j context) : Program (Option (Bits n)) (N₀).memory :=
  OwfCommit.CHVSourceInput.reportMap
    ((prefixProgram X c j context K v).continueWith (terminal X c j context v)) (Option.map Prod.fst)

theorem atTag_law (v : Key (normal := normal) c j context) :
    labels (atTag X c j context K v) (N₀).initial =
      ((CHVNativeInversion.joint X c j context K v).map (Option.map Prod.fst)) := by
  rw [atTag,OwfCommit.CHVJointOracle.labels_report,OwfCommit.CHVJointOracle.labels_continue]
  apply congrArg (PMF.map _)
  apply congrArg (PMF.bind _)
  funext o
  rcases o with ⟨_ | frame,ρ⟩
  · simp [terminal,CHVNativeInversion.after,OwfCommit.CHVJointOracle.labels_pure]
  · rfl

def challengeAt (θ : Fin contexts) (y : Bits (d n)) : Program (Option (Bits n)) (N₀).memory :=
  (UniformCollision.fairBits (N₀).memory ((S₀).seedWidth θ)).continueWith fun s =>
    atTag X c j context K ⟨θ,s,(S₀).label θ s y⟩

def challenge (y : Bits (d n)) : Program (Option (Bits n)) (N₀).memory :=
  (Program.draw context (N₀).memory).continueWith (fun θ => challengeAt X c j context K θ y)

theorem challenge_law (y : Bits (d n)) :
    labels (challenge X c j context K y) (N₀).initial = CHVNativeInversion.read X c j context K y := by
  unfold challenge
  rw [OwfCommit.CHVJointOracle.labels_continue,Program.run_draw,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext θ
  dsimp only [Function.comp_apply]
  unfold challengeAt UniformCollision.fairBits
  rw [OwfCommit.CHVJointOracle.labels_continue,Program.run_draw,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext s
  exact atTag_law X c j context K _

/-- A singleton context implements the experiment without sampling a
context from an externally supplied distribution. -/
theorem singleton_law (K : Queries X c j (PMF.pure (0 : Fin 1))) (y : Bits (d n)) :
    labels (challengeAt X c j (PMF.pure 0) K 0 y) (N₀).initial =
      CHVNativeInversion.read X c j (PMF.pure 0) K y := by
  rw [← challenge_law]
  simp [challenge,OwfCommit.CHVJointOracle.labels_continue,Program.run_draw,PMF.bind_map,PMF.pure_bind]

end
end OwfCommit.InverterInstrument
