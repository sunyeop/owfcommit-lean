import V19BranchProofEndpoint
import V19BranchProofPadded
import V19EmitProofFamily

/-! Specialization to the calibrated finite family used in the
averaged security argument. -/
namespace OwfCommit.V19BranchProofFamily

open ClassicalInteraction V19PublicKey
open V19RecordProofConcrete (parameters)
open V19PropagateProof (precision precision_pos)
open V19CHVPrefixExecution (Pick)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound V19InverterTapeTheorem.family
open private OwfCommit.V19PublicModel.Protocol from V19PublicModel

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : V19IndexedWireHash.Code I) (W : V19FairTapeMachine.WidthCode d)
  (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)
  (u : V19UniformSender.Program) (sign : Bool) (k a t n : ℕ)
  (h : (V19Grid.schedule I.wire f).normal n = true)

local notation "P₀" => OwfCommit.V19PublicModel.Protocol I f
local notation "J" => V19UniformSender.interpreter
local notation "N" => V19EndProofDilation.native I f
local notation "S" => V19InverterTapeTheorem.family J N ideal u sign k a
local notation "G" => (S).sender n h
local notation "A" => (G).circuit
local notation "b" => (S).measured.width n
local notation "cfg" => (V19CHVIdealBound.calibration ideal).cfg
local notation "r" => precision (V19SourceExtraction.pivots n (d n)) n t

variable (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))

theorem sender : G = parameters I f n h sign k P₀ u := by
  unfold V19InverterTapeTheorem.family
  rfl

theorem rows : V19EmitProofFamily.rows J N ideal u sign k a t n h c j =
    V19EmitProofRows.rows
      ((((G).setup b).input b).native) c j cfg r
      (precision_pos _ _ _) := rfl

variable (slot : ℕ) (cut : Fin (V19SourceExtraction.pivots n (d n)+1))

abbrev bounded :=
  V19BranchProofPadded.bounded hf C W P₀ u n h sign k b c j cfg t slot cut

abbrev length :=
  V19BranchProofPadded.length hf C W P₀ u n h sign k b c j cfg t slot cut

abbrev live :=
  V19BranchProofPadded.live hf C W P₀ u n h sign k b c j cfg t slot cut

end
end OwfCommit.V19BranchProofFamily
