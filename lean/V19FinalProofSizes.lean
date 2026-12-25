import V19TargetProofSchedule
import V19RecordProofSetup

/-! Public parameters of the scheduled recorder, computed from the same
encoded input as its controller. -/
namespace OwfCommit.V19FinalProof

open V19StackProofCode (Word)
open V19PublicKey (Index)
open V19TargetProofSchedule (Num)
open V19RecordProofSetup (installed)

set_option maxHeartbeats 700000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

variable {X : Type} {n : X → ℕ} {d : ℕ → ℕ}
    {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true} {sign : Bool} {a : ℕ}

structure Sizes (r : X → ℕ) (u : X → Word)
    (G : ∀ x, V19RootScheduledSetup.Parameters I f (n x) (h x) sign a)
    (b : X → ℕ) : Prop where
  precision : Num r u (fun x => (G x).precision (b x))
  pairs : Num r u (fun x => V19UniformEstimateCutoff.pairs ((G x).precision (b x)))
  count : Num r u (fun x => (installed (G x) (b x)).T)
  padded : Num r u (fun x => (installed (G x) (b x)).padded)
  seed : Num r u (fun x => V19SourceExtraction.fingerprintBits (d (n x)) (b x))
  output : Num r u (fun x => V19Parameters.output (n x) 0)
  pivots : Num r u (fun x => V19SourceExtraction.pivots (n x) (d (n x)))

end OwfCommit.V19FinalProof
