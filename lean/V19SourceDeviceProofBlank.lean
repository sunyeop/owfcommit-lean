import V19RecordProofConcrete
import V19EndLiftProofSourceStop
import V19SourceDeviceProofOverwrite

/-! The recorder's blank is given in product coordinates. Its sender component
is the ordinary zero basis state, independently of the bank's enumeration. -/
namespace OwfCommit.V19SourceDeviceProof

open ClassicalInteraction V19PublicKey
open V19EndLiftProofSource (bank)
open V19RecordProofConcrete (parameters)
open V19UniformSender (memory)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule V19CommonPhysicalRoot.masks
  V19PublicModelSchedule.trials V19HeavyCommonWorkspace.atPrefix V19CommonPhysicalRoot.nativeFamily

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : V19UniformSender.Program)

local notation "G" => parameters I f n h sign a P A

theorem blank_pair :
    (bank G).coordinates (G).blank = ((0 : Fin (memory A n)), V19EndLiftProofSource.zero G) :=
  (bank G).coordinates.apply_symm_apply ((0 : Fin (memory A n)), V19EndLiftProofSource.zero G)

theorem blank_zero :
    ((bank G).coordinates (G).blank).1 = (0 : Fin (memory A n)) :=
  congrArg Prod.fst (blank_pair I f n h sign a P A)

end
end OwfCommit.V19SourceDeviceProof
