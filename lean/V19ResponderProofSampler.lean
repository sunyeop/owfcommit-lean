import V19ResponderProofExact
import V19RecordProofFull

/-! The physical recorder supplies all premises for the fixed-input sampler. -/
namespace OwfCommit.V19ResponderProofSampler

open Filter NativeTargetHash
open V19PublicKey (Index)
open V19FairTapeMachine (Code append WidthCode)
open V19UniformInverter (backend)
open V19LengthProofRead (observe)
open V19ResponderProofLaw (input Samplable)
open V19UniformCollisionBackend (index typedHash)
open V19UniformCollisionRegistration (Request compileRequest)
open V19UniformSender (interpreter)
open V19EndProofDilation (native)
open V19PadProofNormalize (Secure)
open V19RecordProofFull (physical)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1600000
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) (hf : Secure f) (C : V19IndexedWireHash.Code I)
    (W : WidthCode d)

local notation "registered" => compileRequest I f interpreter (native I f) q

include hf C W

/-- One program works for all large lengths, keys and targets. -/
theorem exactLaw :
    ∃ P : Code backend (input I), ∀ᶠ n in atTop,
      ∀ (key : Bits (I.length n)) (y : Bits (F.input n)),
        (typedHash F registered).baseResponse a n (I.index n key) y =
          observe P n (F.input n) (append key y) :=
  V19ResponderProofExact.sampler hf C W (physical I f q a hf C W)

theorem samplable : Samplable (index I registered) a :=
  V19ResponderProofBuilt.samplable hf C W (physical I f q a hf C W)

end
end OwfCommit.V19ResponderProofSampler

