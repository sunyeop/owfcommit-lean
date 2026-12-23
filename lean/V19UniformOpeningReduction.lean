import V19SharedOpeningProgram
import V19HonestReplyWidth

/-! The uniform NP opening reduction inherits the public row widths and
the reached response capacity from the two machines of the prover. Its
remaining inputs are physical opening code and its primitive accuracy. -/
namespace OwfCommit.V19UniformOpeningReduction

open ArgumentReduction ClassicalInteraction Filter SimulatorCost
open V19SharedOpeningProgram V19PublicModelAsymptotic

noncomputable section

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : V19Grid.KeyWire F) (f : FunctionFamily d)
  {G H : GateSet} {Code : Type} (generate : BitProtocol → Code → ℕ → V19SharedOpening.Opening G H)

local notation "P" => V19PublicTheorem.protocol key f

def widths (A : Program R) (n : ℕ) : V19NPEncodedProgram.Widths Message :=
  uniformWidths A n (V19HonestReplyWidth.bound key d n)

def binarySource (A : Program R) (n : ℕ) : NativeSenderOpening.Circuit :=
  V19NPBinarySender.circuit (uniformFamily R) D uniformGenerators uniformGenerator_polynomial
    key f A n (widths (d := d) key A n) (uniformWorkspace A n)

/-- Register one target program at each precision. The source encoding
and the primitive gate certificate refer to the same measured program. -/
structure Reduction where
  program : Program R → ℕ → Code
  certifies : ∀ A precision, ∃ degree, ∀ᶠ n in atTop,
    let words := generate P (program A precision) n
    ∃ budget : V19SharedOpening.Opening.Budget words,
      Nonempty (V19NativeSenderEncoding.Encoding (binarySource D key f A n) words.register.ideal) ∧
      budget.work ((P).rounds n) ≤ (n+1)^degree ∧
      budget.ε ≤ inversePower n (precision+degree+1)

namespace Reduction

variable {D key f generate} (L : Reduction D key f generate)

def compilation : V19SharedOpening.Compilation D (uniformFamily R) uniformGenerators
    uniformGenerator_polynomial key f generate where
  widths := widths (d := d) key
  workspace := uniformWorkspace
  program := L.program
  degree A precision := Classical.choose (L.certifies A precision)
  bounds A := Eventually.of_forall fun n =>
    uniformCodecBounds (D := D) key f A n _ (fun r t m _ _ => V19HonestReplyWidth.reply_length key f n r t m)
  reached A := Eventually.of_forall fun n => uniformReachedFits (D := D) key f A n (widths (d := d) key A n)
  operations A precision := Classical.choose_spec (L.certifies A precision)

def gateCompilation : V19GateOpening.Compilation D (uniformFamily R) uniformGenerators
    uniformGenerator_polynomial (V19SharedOpening.interpreter generate) key f G H :=
  L.compilation.toGateOpening D (uniformFamily R) uniformGenerators uniformGenerator_polynomial key f generate

def realization : V19NPPrecisionSoundness.Realization D (uniformFamily R) uniformGenerators
    uniformGenerator_polynomial (V19SharedOpening.interpreter generate) key f :=
  L.gateCompilation.realization D (uniformFamily R) uniformGenerators uniformGenerator_polynomial
    (V19SharedOpening.interpreter generate) key f G H

end Reduction
end
end OwfCommit.V19UniformOpeningReduction
