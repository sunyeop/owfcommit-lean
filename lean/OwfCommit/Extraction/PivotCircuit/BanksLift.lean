import OwfCommit.Extraction.PivotCircuit.BanksGate
import OwfCommit.Extraction.PivotCircuit.BanksPath

/-! Lift the canonical pivot to a complete spectator bank. No reachability
condition is needed on the input, and all row records are preserved. -/
namespace OwfCommit.PivotCircuitBanksLift

open Matrix ClassicalInteraction NativeSenderOpening CHVWireOracle
open CHVPivotColumnsNative HeavyWorkspaceSender
open CHVFullSpaceNode (Workspace initRegister basis gate)
open PivotCircuitCode (record Path on_path off_path)
open PivotCircuitBanksPath
open PivotCircuitBanksGate (Rows)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1300000

variable {s : ℕ} (C : Circuit) (L : Layout C.memory s) (O : Layout C.output s) (z : Fin s)
  (live : Transcript → Bool) (offset pos w : ℕ) (q : Coordinate C)

local notation "U" => circuit C L O z
local notation "time" => (offset+2*pos)
local notation "row₀" => InteractiveHashing.encodeRow (n := w) pos
local notation "P" => CHVCoherentRow.rowProgram C live offset pos w q
local notation "P₁" => CHVCoherentRow.rowProgram U live offset pos w q
local notation "W" => workspace C L O z live q offset pos w

def lift : Rows P P₁ L.coordinates.symm where
  slot := W
  blank := rfl
  bit := binary_eq C L O z live q offset pos w
  ctl := ctl_eq C L O z live q offset pos w
  column := by
    intro h i j x a b
    by_cases found : ∃ v, x = record C live offset pos w q h v
    · obtain ⟨v,rfl⟩ := found
      rw [record_eq]
      have h₀ := on_path C live offset pos w q h v i j
      have h₁ := on_path U live offset pos w q h
        (chrono C L O z live time q (row₀ h) v) (L.coordinates.symm (i,a)) (L.coordinates.symm (j,b))
      rw [chrono_op,L.extend_entry,← h₀] at h₁
      exact h₁
    · have absent (v) : W x ≠ record U live offset pos w q h v := by
        obtain ⟨y,rfl⟩ := (chrono C L O z live time q (row₀ h)).surjective v
        rw [← record_eq]
        exact fun e => found ⟨y,(W).injective e⟩
      have h₀ := off_path C live offset pos w q h x i j (fun v e => found ⟨v,e⟩)
      have h₁ := off_path U live offset pos w q h (W x)
        (L.coordinates.symm (i,a)) (L.coordinates.symm (j,b)) absent
      exact h₁.trans (by split <;> [exact h₀.symm; rfl])

end
end OwfCommit.PivotCircuitBanksLift
