import OwfCommit.Extraction.PivotCircuit.BanksInstalled
import OwfCommit.Extraction.PivotCircuit.BanksPlan
import OwfCommit.Extraction.PivotCircuit.Basic
import OwfCommit.Circuits.RowSynthesis.Family
import OwfCommit.Extraction.SenderMemory.Dilation

/-! For the finite family, both retained banks can be left untouched
during a row. The only preparation required is the original sender's. -/
namespace OwfCommit.PivotCircuitBanks

open ClassicalInteraction PublicHashKey
open CHVWireOracle (selectedOffset Coordinate)
open EffectBound (precision precision_pos)
open CHVPrefixExecution (Pick)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 540000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family
open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : SenderMachine.Program) (sign : Bool) (k a t n : ℕ)
  (h : (ProtocolGrid.schedule I.wire f).normal n = true)

local notation "P₀" => OwfCommit.PublicModel.Protocol I f
local notation "J" => SenderMachine.interpreter
local notation "N" => SenderMemoryDilation.native I f
local notation "S" => InverterTapeTheorem.family J N ideal u sign k a
local notation "G" => (S).sender n h
local notation "A" => (G).circuit
local notation "b" => (S).measured.width n
local notation "cfg" => (CHVIdealBound.calibration ideal).cfg
local notation "r" => precision (TreeSourceExtraction.pivots n (d n)) n t

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

theorem sender : A = (J).circuit P₀ u n := by
  unfold InverterTapeTheorem.family
  rfl

/-- This alias specializes the indexed theorem before introducing the
chosen position and the dependent recorder control. -/
abbrev pull_expand :=
  PivotCircuitBanksInstalled.pull_expand G b c j cfg r (precision_pos _ _ _)

/-- Transport for arbitrary memory padding and any reachable bank stage. -/
abbrev transfer :=
  PivotCircuitBanksInstalled.transfer G b c j cfg r (precision_pos _ _ _)

def prepare {v : ℕ} {g : (ProtocolGrid.schedule I.wire f).normal v = true}
    {s : Bool} {l : ℕ} (U : RootScheduledSetup.Parameters I f v g s l) (m : ℕ)
    (i : Fin ((ProtocolGrid.schedule I.wire f).componentsPred v+1))
    (o : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred v+1))
    (p : Pick (((U.setup m).input m).native)) (pos w : ℕ)
    (q : Coordinate ((J).circuit P₀ u v))
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : IndexedWireHash.Code I) (W : FairTapeMachine.WidthCode d) :=
  PivotCircuit.prep hf C W P₀ u
    ⟨v,selectedOffset (((U.setup m).input m).native) i o p,pos,w,q.1,q.2⟩

abbrev prep := prepare u G b c j

end
end OwfCommit.PivotCircuitBanks
