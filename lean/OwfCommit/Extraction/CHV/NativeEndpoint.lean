import OwfCommit.Extraction.CHV.LocalCall
import OwfCommit.Extraction.CHV.HonestExecution
import OwfCommit.Extraction.CHV.FixedCHVEndpoint

/-!
For each public target, run the CHV procedure at a fixed accuracy on the selected
sender's state. The lower bound uses the probability of the pair measurement on the
sender's output.
-/
namespace OwfCommit.CHVNativeEndpoint

open TerminalWitness NativeSourceInversion PublicHashKey OperationalPooledCHV
open CHVRetainedCall CHVSourceInput
open scoped Classical ENNReal
noncomputable section
set_option quotPrecheck false

open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.FixedCHVEndpoint.extractionDenominator from OwfCommit.Extraction.CHV.FixedCHVEndpoint
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {k b : ℕ}
  (X : Native I f n h sign k b)
private abbrev Component := Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1)
private abbrev Rep := Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1)
variable (c : Component (I := I) (f := f) (n := n)) (j : Rep (I := I) (f := f) (n := n))

local notation "cut₀" => (OwfCommit.OperationalPooledCHV.contextCut (normal := h) c j)
local notation "fp" => (TreeSourceExtraction.fingerprints (d n) b)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (d n) b; positivity⟩⟩
local notation "normal₀" => ((ProtocolGrid.normal_iff I.wire f n).mp h)
local notation "input₀" => (CHVSourceInput.selectedInitial X c j)
local notation "norm₀" => (CHVSourceInput.selectedInitial_unit X c j)

structure Procedure where
  contexts : ℕ
  context : PMF (Fin contexts)
  locals : ∀ v : (TreeSourceExtraction.schedule (d := d n) cut₀ context).Context,
    CHVLocalCall.Local (CHVSourceInput.selectedProgram X c j)
      (fun tag => match tag with | some (_,some _) => true | _ => false) cut₀ context (f n) normal₀ fp v

namespace Procedure

variable {X c j} (P : Procedure X c j)

abbrev seeded (v : (TreeSourceExtraction.schedule (d := d n) cut₀ P.context).Context) :=
  CHVLocalCall.code (CHVSourceInput.selectedProgram X c j) X.recorder.circuit.memory
    (fun tag => match tag with | some (_,some _) => true | _ => false) (P.locals v)

abbrev call (v : (TreeSourceExtraction.schedule (d := d n) cut₀ P.context).Context) := (P.seeded v).call

def products (v : (TreeSourceExtraction.schedule (d := d n) cut₀ P.context).Context) :
    Products (P.call v) input₀ norm₀ := (P.seeded v).products input₀ norm₀

abbrev readout : TreeSourceExtraction.Readout cut₀ P.context (f n) fp :=
  fun v => CHVRetainedCall.readout (P.call v) input₀ norm₀ (P.products v)

def observation := ∑ v, (TreeSourceExtraction.schedule (d := d n) cut₀ P.context).weight v *
  original (P.call v) input₀ norm₀

theorem observation_eq : P.observation =
    (TreeSourceExtraction.family cut₀ P.context (f n) fp P.readout).terminal.originalMass := by
  rw [NativeSourceInversion.Family.terminal_original]
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (_ * ·) (original_eq (P.call v) input₀ norm₀)

/-- The external CHV extraction guarantee at its public input accuracy, for
the original observed call of this physical procedure. -/
def Extracts (constant : ℕ+) (ε : ℝ) : Prop :=
  0 < ε → ε < CHVHonestExecution.score X c j P.context →
    ε^2 / OwfCommit.FixedCHVEndpoint.extractionDenominator (d := d) (n := n) constant ≤ P.observation

def endpoint (constant : ℕ+) (ε : ℝ) (chv : P.Extracts constant ε) :
    FixedCHVEndpoint.FixedEndpoint X constant ε c j where
  contexts := P.contexts
  context := P.context
  readout := P.readout
  chv pos pair := (chv pos (pair.trans_eq (CHVHonestExecution.score_eq X c j P.context).symm)).trans_eq P.observation_eq

end Procedure
end
end OwfCommit.CHVNativeEndpoint
