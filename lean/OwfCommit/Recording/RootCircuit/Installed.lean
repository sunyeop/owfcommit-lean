import OwfCommit.Recording.RootCircuit.Guard
import OwfCommit.Recording.Roots.RootScheduledSetup

/-! Identification of the guarded, freshly sampled instrument with the
actual scheduled trial, including the common rank padding. -/
namespace OwfCommit.RootCircuitInstalled

open ClassicalInteraction NativeSenderOpening PublicHashKey
open RepairOperation (Exact)
open TrialSubspace (Run)
open RootCircuitGuard (gated guarded)
open CommonPhysicalRoot (select nativeFamily)
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule CommonPhysicalRoot.masks

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n a : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
  (G : RootScheduledSetup.Parameters I f n h sign a)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (m : Message)
  (ctrl : G.circuit.Control) {D k s : ℕ}

local notation "mode" => select I f G.circuit n i t m ctrl
local notation "pos" => OwfCommit.PublicModel.positive I f h
local notation "fam" => nativeFamily I f G.circuit n h G.reflects sign pos

def eligible : Prop := (mode).isSome = true

theorem installed (e : Fin G.circuit.memory ↪ Fin D)
    (Q : Run (Option (Bits (F.width n))) D k s)
    (ok : Exact e Q.plan s (PrivateRootTrial.instrument I f G.circuit
      (ExchangeGrammar.rule I.wire f) n i h G.reflects sign pos t m ctrl)) :
    Exact e (gated (eligible G i t m ctrl) none Q).plan s
      (HeavyCommonWorkspace.atPrefix fam mode) := by
  refine guarded fam mode e (eligible G i t m ctrl) none Q ?_ ?_
  · unfold eligible select
    split
    · exact fun _ => ok
    · simp
  · unfold eligible select
    split
    · simp
    · exact fun _ => rfl

end
end OwfCommit.RootCircuitInstalled
