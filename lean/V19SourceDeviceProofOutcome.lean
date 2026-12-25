import V19EndProofPosition
import V19HeavyFreshTrial

/-! Reconstruct the sender witness from the two retained fields of
a successful coordinate read. -/
namespace OwfCommit.V19SourceDeviceProof
open V19EndProofModel (Position protocol sender)
open V19UniformSender (Program width)
open V19SecondReadout NativeSenderOpening V19PublicKey
open V19FiniteGateSet (basis)
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {i : Fin ((V19Grid.schedule I.wire f).copies.count n)}

abbrev Second (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (p : Position I f H n) :=
  Row (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f) n i
    (localTest (sender I f H n) (protocol I f) n p)

def outcome (H : Program) (p : Position I f H n) (D : Second I f H n i p)
    (h : (V19Grid.schedule I.wire f).normal n = true) (positive : 1 ≤ n)
    (z : Option (Bits (width H n+1))) : V19HeavyFreshTrial.Opened I f n :=
  V19HeavyFreshTrial.encode I f n i h
    ((z.bind fun y => (V19UnlistedOpening.publicWord D positive).map fun w =>
      ⟨p.transcript,p.control,y 0,basis _ (Fin.tail y),w⟩) :
      Option (V19SampledWitness.Report (sender I f H n) (F.width n)))

end
end OwfCommit.V19SourceDeviceProof
