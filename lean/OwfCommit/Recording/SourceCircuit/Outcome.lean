import OwfCommit.Extraction.SenderMemory.Position
import OwfCommit.Recording.HeavySources.FreshTrial

/-! Reconstruct the sender witness from the two retained fields of
a successful coordinate read. -/
namespace OwfCommit.SourceCircuit
open SenderMemoryModel (Position protocol sender)
open SenderMachine (Program width)
open SecondReadout NativeSenderOpening PublicHashKey
open FiniteGateSet (basis)
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)}

abbrev Second (I : Index F) (f : FunctionFamily d) (H : Program) (n : ℕ)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (p : Position I f H n) :=
  Row (ProtocolGrid.schedule I.wire f) (ExchangeGrammar.rule I.wire f) n i
    (localTest (sender I f H n) (protocol I f) n p)

def outcome (H : Program) (p : Position I f H n) (D : Second I f H n i p)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true) (positive : 1 ≤ n)
    (z : Option (Bits (width H n+1))) : HeavyFreshTrial.Opened I f n :=
  HeavyFreshTrial.encode I f n i h
    ((z.bind fun y => (UnlistedOpening.publicWord D positive).map fun w =>
      ⟨p.transcript,p.control,y 0,basis _ (Fin.tail y),w⟩) :
      Option (SampledWitness.Report (sender I f H n) (F.width n)))

end
end OwfCommit.SourceCircuit
