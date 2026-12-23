import V19CHVLocalCall
import V19CHVHonestExecution
import V19FixedCHVEndpoint

/-! One fixed-accuracy CHV call per public target. The input is prepared by
the selected v19 sender and the coarse success guarantee refers to the
original pair measurement on that circuit's output. -/
namespace OwfCommit.V19CHVNativeEndpoint

open TerminalWitness NativeSourceInversion V19PublicKey V19OperationalPooledCHV
open V19CHVRetainedCall V19CHVSourceInput
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false

open private OwfCommit.V19OperationalPooledCHV.contextCut from V19OperationalPooledCHV
open private OwfCommit.V19FixedCHVEndpoint.extractionDenominator from V19FixedCHVEndpoint
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
  (X : Native I f n h sign k b)
private abbrev Component := Fin ((V19Grid.schedule I.wire f).componentsPred n+1)
private abbrev Rep := Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1)
variable (c : Component (I := I) (f := f) (n := n)) (j : Rep (I := I) (f := f) (n := n))

local notation "cut₀" => (OwfCommit.V19OperationalPooledCHV.contextCut (normal := h) c j)
local notation "fp" => (V19SourceExtraction.fingerprints (d n) b)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ V19SourceExtraction.fingerprintBits (d n) b; positivity⟩⟩
local notation "normal₀" => ((V19Grid.normal_iff I.wire f n).mp h)
local notation "input₀" => (V19CHVSourceInput.selectedInitial X c j)
local notation "norm₀" => (V19CHVSourceInput.selectedInitial_unit X c j)

structure Procedure where
  contexts : ℕ
  context : PMF (Fin contexts)
  locals : ∀ v : (V19SourceExtraction.schedule (d := d n) cut₀ context).Context,
    V19CHVLocalCall.Local (V19CHVSourceInput.selectedProgram X c j)
      (fun tag => match tag with | some (_,some _) => true | _ => false) cut₀ context (f n) normal₀ fp v

namespace Procedure

variable {X c j} (P : Procedure X c j)

abbrev seeded (v : (V19SourceExtraction.schedule (d := d n) cut₀ P.context).Context) :=
  V19CHVLocalCall.code (V19CHVSourceInput.selectedProgram X c j) X.recorder.circuit.memory
    (fun tag => match tag with | some (_,some _) => true | _ => false) (P.locals v)

abbrev call (v : (V19SourceExtraction.schedule (d := d n) cut₀ P.context).Context) := (P.seeded v).call

def products (v : (V19SourceExtraction.schedule (d := d n) cut₀ P.context).Context) :
    Products (P.call v) input₀ norm₀ := (P.seeded v).products input₀ norm₀

abbrev readout : V19SourceExtraction.Readout cut₀ P.context (f n) fp :=
  fun v => V19CHVRetainedCall.readout (P.call v) input₀ norm₀ (P.products v)

def observation := ∑ v, (V19SourceExtraction.schedule (d := d n) cut₀ P.context).weight v *
  original (P.call v) input₀ norm₀

theorem observation_eq : P.observation =
    (V19SourceExtraction.family cut₀ P.context (f n) fp P.readout).terminal.originalMass := by
  rw [NativeSourceInversion.Family.terminal_original]
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (_ * ·) (original_eq (P.call v) input₀ norm₀)

/-- The external CHV extraction guarantee at its public input accuracy, for
the original observed call of this physical procedure. -/
def Extracts (constant : ℕ+) (ε : ℝ) : Prop :=
  0 < ε → ε < V19CHVHonestExecution.score X c j P.context →
    ε^2 / OwfCommit.V19FixedCHVEndpoint.extractionDenominator (d := d) (n := n) constant ≤ P.observation

def endpoint (constant : ℕ+) (ε : ℝ) (chv : P.Extracts constant ε) :
    V19FixedCHVEndpoint.FixedEndpoint X constant ε c j where
  contexts := P.contexts
  context := P.context
  readout := P.readout
  chv pos pair := (chv pos (pair.trans_eq (V19CHVHonestExecution.score_eq X c j P.context).symm)).trans_eq P.observation_eq

end Procedure
end
end OwfCommit.V19CHVNativeEndpoint
