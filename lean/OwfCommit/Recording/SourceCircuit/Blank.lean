import OwfCommit.Recording.Controller.Concrete
import OwfCommit.Extraction.TerminalLift.SourceStop
import OwfCommit.Recording.SourceCircuit.Overwrite

/-! The recorder's blank is given in product coordinates. Its sender component
is the ordinary zero basis state, independently of the bank's enumeration. -/
namespace OwfCommit.SourceCircuit

open ClassicalInteraction PublicHashKey
open TerminalLiftSource (bank)
open RecorderControllerConcrete (parameters)
open SenderMachine (memory)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule CommonPhysicalRoot.masks
  PublicModelSchedule.trials HeavyCommonWorkspace.atPrefix CommonPhysicalRoot.nativeFamily

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : SenderMachine.Program)

local notation "G" => parameters I f n h sign a P A

theorem blank_pair :
    (bank G).coordinates (G).blank = ((0 : Fin (memory A n)), TerminalLiftSource.zero G) :=
  (bank G).coordinates.apply_symm_apply ((0 : Fin (memory A n)), TerminalLiftSource.zero G)

theorem blank_zero :
    ((bank G).coordinates (G).blank).1 = (0 : Fin (memory A n)) :=
  congrArg Prod.fst (blank_pair I f n h sign a P A)

end
end OwfCommit.SourceCircuit
