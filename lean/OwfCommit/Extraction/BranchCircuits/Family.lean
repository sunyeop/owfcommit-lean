import OwfCommit.Extraction.BranchCircuits.Endpoint
import OwfCommit.Extraction.BranchCircuits.Padded
import OwfCommit.Circuits.RowSynthesis.Family

/-! Specialization to the calibrated finite family used in the
averaged security argument. -/
namespace OwfCommit.BranchCircuitFamily

open ClassicalInteraction PublicHashKey
open RecorderControllerConcrete (parameters)
open EffectBound (precision precision_pos)
open CHVPrefixExecution (Pick)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound InverterTapeTheorem.family
open private OwfCommit.PublicModel.Protocol from OwfCommit.Binding.Reduction.PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : IndexedWireHash.Code I) (W : FairTapeMachine.WidthCode d)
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

theorem sender : G = parameters I f n h sign k P₀ u := by
  unfold InverterTapeTheorem.family
  rfl

theorem rows : RowSynthesisFamily.rows J N ideal u sign k a t n h c j =
    RowSynthesisRows.rows
      ((((G).setup b).input b).native) c j cfg r
      (precision_pos _ _ _) := rfl

variable (slot : ℕ) (cut : Fin (TreeSourceExtraction.pivots n (d n)+1))

abbrev bounded :=
  BranchCircuitPadded.bounded hf C W P₀ u n h sign k b c j cfg t slot cut

abbrev length :=
  BranchCircuitPadded.length hf C W P₀ u n h sign k b c j cfg t slot cut

abbrev live :=
  BranchCircuitPadded.live hf C W P₀ u n h sign k b c j cfg t slot cut

end
end OwfCommit.BranchCircuitFamily
