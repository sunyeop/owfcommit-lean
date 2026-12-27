import OwfCommit.Circuits.RowSynthesis.Node
import OwfCommit.Circuits.EffectBounds.Challenge

/-! Finite sign probes at the original label width, including
at later, shorter rows. -/
namespace OwfCommit.RowSynthesisRows

open PublicHashKey OperationalPooledCHV CHVPrefixExecution CHVQueryStrategy
open EffectBound RowSynthesisCoin CHVJointOracle InverterTapeTheorem
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
attribute [local irreducible] ProtocolGrid.schedule

open private OwfCommit.CHVPaperEndpoint.q_pos from OwfCommit.Extraction.CHV.PaperEndpoint

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (cfg : CHVDiscreteCut.Parameters) (r : ℕ) (hr : 0 < r)

local notation "q₀" => TreeSourceExtraction.labelWidth n (d n)
local notation "m₀" => TreeSourceExtraction.pivots n (d n)
local notation "N₀" => X.recorder.circuit

def coin (normal : (ProtocolGrid.schedule I.wire f).normal n = true) :=
  calibrated cfg q₀ (by exact_mod_cast OwfCommit.CHVPaperEndpoint.q_pos normal)

def rows (hr : 0 < r) : RowFamily X := fun p =>
  RowSynthesisNode.nativeNode X c j p (coin cfg normal) r hr

theorem near (hr : 0 < r) : ∀ p, NodesNear (idealRows X c j cfg p)
    (rows X c j cfg r hr p) (4*(r:ℝ)⁻¹) := by
  intro p
  have e : (coin cfg normal).η = (cfg.coin:ℝ) / q₀ := calibrated_η _ _
  have same : idealRows X c j cfg p =
      CHVFullSpaceNode.nativeNode X c j p (coin cfg normal).η
        (coin cfg normal).η_pos (coin cfg normal).η_le := by
    unfold idealRows
    congr 1
    exact e.symm
  rw [same]
  exact RowSynthesisNode.native_near X c j p _ r hr

theorem challenge (hr : 0 < r) {contexts : ℕ} (context : PMF (Fin contexts))
    (cut : Fin (m₀+1)) (y : Bits (d n)) :
    success (f n) y (labels (runChallenge X c j context (idealRows X c j cfg) cut y) (N₀).initial) ≤
      success (f n) y (labels (runChallenge X c j context (rows X c j cfg r hr) cut y) (N₀).initial)
      + cut.val * (4*(r:ℝ)⁻¹) :=
  challenge_success X c j context cut (by positivity) (near X c j cfg r hr) y

end
end OwfCommit.RowSynthesisRows
