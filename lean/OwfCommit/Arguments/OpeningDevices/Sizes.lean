import OwfCommit.Hashing.TargetReduction.Schedule
import OwfCommit.Recording.Controller.Setup

/-! Public parameters of the scheduled recorder, computed from the same
encoded input as its controller. -/
namespace OwfCommit.OpeningDevice

open StackProgramCode (Word)
open PublicHashKey (Index)
open TargetReductionSchedule (Num)
open RecorderControllerSetup (installed)

set_option maxHeartbeats 700000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

variable {X : Type} {n : X → ℕ} {d : ℕ → ℕ}
    {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true} {sign : Bool} {a : ℕ}

structure Sizes (r : X → ℕ) (u : X → Word)
    (G : ∀ x, RootScheduledSetup.Parameters I f (n x) (h x) sign a)
    (b : X → ℕ) : Prop where
  precision : Num r u (fun x => (G x).precision (b x))
  pairs : Num r u (fun x => UniformEstimateCutoff.pairs ((G x).precision (b x)))
  count : Num r u (fun x => (installed (G x) (b x)).T)
  padded : Num r u (fun x => (installed (G x) (b x)).padded)
  seed : Num r u (fun x => TreeSourceExtraction.fingerprintBits (d (n x)) (b x))
  output : Num r u (fun x => ThresholdParameters.output (n x) 0)
  pivots : Num r u (fun x => TreeSourceExtraction.pivots (n x) (d (n x)))

end OwfCommit.OpeningDevice
