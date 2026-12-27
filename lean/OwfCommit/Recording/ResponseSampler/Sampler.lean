import OwfCommit.Recording.ResponseSampler.Exact
import OwfCommit.Recording.Controller.Full

/-! The physical recorder supplies all premises for the fixed-input sampler. -/
namespace OwfCommit.ResponseSampler

open Filter NativeTargetHash
open PublicHashKey (Index)
open FairTapeMachine (Code append WidthCode)
open UniformInverter (backend)
open LengthPreservingHashRead (observe)
open ResponseSamplerLaw (input Samplable)
open UniformCollisionBackend (index typedHash)
open UniformCollisionRegistration (Request compileRequest)
open SenderMachine (interpreter)
open SenderMemoryDilation (native)
open LengthNormalization (Secure)
open RecorderControllerFull (physical)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1600000
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : Family} (I : Index F) (f : FunctionFamily d)
    (q : ℕ+) (a : Request interpreter) (hf : Secure f) (C : IndexedWireHash.Code I)
    (W : WidthCode d)

local notation "registered" => compileRequest I f interpreter (native I f) q

include hf C W

/-- One program works for all large lengths, keys and targets. -/
theorem exactLaw :
    ∃ P : Code backend (input I), ∀ᶠ n in atTop,
      ∀ (key : Bits (I.length n)) (y : Bits (F.input n)),
        (typedHash F registered).baseResponse a n (I.index n key) y =
          observe P n (F.input n) (append key y) :=
  ResponseSamplerExact.sampler hf C W (physical I f q a hf C W)

theorem samplable : Samplable (index I registered) a :=
  ResponseSamplerBuilt.samplable hf C W (physical I f q a hf C W)

end
end OwfCommit.ResponseSampler
