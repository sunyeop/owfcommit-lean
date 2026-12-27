import OwfCommit.Circuits.RowSynthesis.Respond
import OwfCommit.Circuits.RowSynthesis.Capture
import OwfCommit.Circuits.RowSynthesis.Row
import OwfCommit.Circuits.EffectBounds.Branch

/-! A full finite-probe node for all native row programs. The two
stages of a switch operate on the identical retained memory, including
the dirty sender workspace. -/
namespace OwfCommit.RowSynthesisNode

open Matrix ClassicalInteraction HeavyParentInstrument EffectBound
open RowSynthesisCoin CHVFullSpaceNode RowSynthesisRespond RowSynthesisCapture
open private OwfCommit.CHVFullSpaceNode.getLive
  OwfCommit.CHVFullSpaceNode.getSwitched from OwfCommit.Extraction.CHV.FullSpaceNode
open private OwfCommit.CHVSourceInput.reportMap from OwfCommit.Extraction.CHV.SourceInput
open scoped Classical ComplexOrder MatrixOrder
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Generic

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
    (c : Coin) (r : ℕ) (hr : 0 < r)
local notation "D" => CHVFullSpaceNode.dim P
local notation "Y" => Bits (w+1)

def rewind (y : Y) : Program (Option (Bits w × Bool × Q)) D :=
  OwfCommit.CHVSourceInput.reportMap (respond P c r y) OwfCommit.CHVFullSpaceNode.getLive

def next : Option Y → Program (Option (Bits w × Bool × Option Q × Y)) D
  | none => Program.pure none D
  | some z => OwfCommit.CHVSourceInput.reportMap (respond P c r z)
    (Option.map fun (h,b,q) => (h,b,q,z))

def switch (hr : 0 < r) : Program (Option (Bits w × Bool × Q × Y)) D :=
  OwfCommit.CHVSourceInput.reportMap ((capture P c r hr).continueWith (next P c r))
    OwfCommit.CHVFullSpaceNode.getSwitched

include hr in
theorem rewind_near (y : Y) : Near
    (CHVFullSpaceNode.rewind P c.η c.η_pos c.η_le y) (rewind P c r y) (4*(r:ℝ)⁻¹) := by
  have h := (RowSynthesisRespond.near P c r y hr).reportMap
    OwfCommit.CHVFullSpaceNode.getLive rfl
  intro E e l u
  refine (h E e l u).trans ?_
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity)))

theorem switch_near (hr : 0 < r) : Near
    (CHVFullSpaceNode.switch P c.η c.η_pos c.η_le) (switch P c r hr) (4*(r:ℝ)⁻¹) := by
  rw [show 4*(r:ℝ)⁻¹ = 2*(r:ℝ)⁻¹ + 2*(r:ℝ)⁻¹ by ring]
  unfold CHVFullSpaceNode.switch switch CHVIdealStrategy.recordThenRewind
  apply Near.reportMap _ _ rfl
  apply Near.continueWith (RowSynthesisCapture.near P c r hr) rfl
  rintro (_ | z)
  · exact Near.refl _ (by positivity)
  · exact (RowSynthesisRespond.near P c r z hr).map (fun p => (p.1,p.2.1,p.2.2,z))

end Generic

open CHVPrefixExecution CHVQueryStrategy OperationalPooledCHV PublicHashKey
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
  (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  (pick : Pick X) (coin : Coin) (r : ℕ) (hr : 0 < r)

local notation "N₀" => X.recorder.circuit
local notation "P₀" => CHVCoherentRow.rowProgram N₀ ((ExchangeGrammar.rule I.wire f).valid n)
  (CHVWireOracle.selectedOffset X c j pick)

def nativeNode (hr : 0 < r) : Nodes (Coord X) (N₀).memory := fun pos w q =>
  let P := P₀ pos w q
  ⟨fun y => finishRow P (rewind P coin r y), finishRow P (switch P coin r hr)⟩

theorem native_near (hr : 0 < r) :
    NodesNear (CHVFullSpaceNode.nativeNode X c j pick coin.η coin.η_pos coin.η_le)
      (nativeNode X c j pick coin r hr) (4*(r:ℝ)⁻¹) := by
  intro pos w q
  exact ⟨fun y => RowSynthesisRow.finish _ (rewind_near (P₀ pos w q) coin r hr y),
    RowSynthesisRow.finish _ (switch_near (P₀ pos w q) coin r hr)⟩

end
end OwfCommit.RowSynthesisNode
