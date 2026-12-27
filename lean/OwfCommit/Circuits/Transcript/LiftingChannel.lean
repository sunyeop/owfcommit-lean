import OwfCommit.Circuits.Transcript.Lifting
import OwfCommit.Simulation.PaddedSimulatorRound

/-!
# A simulator channel independent of the reference

The finite channel below contains only private Kraus operators.
Extending it by the identity reproduces the physical execution on
every joint matrix. The extension need not be included in the circuit
generator, the verifier's input description or the private clock.
-/

namespace OwfCommit.TranscriptCircuit

open ArgumentReduction ClassicalInteraction OutputChannel Matrix
open CircuitSimulator (Algorithm isometry)
open CircuitSimulatorTrace (pad_gram)
open TranscriptBridge (attach keep)
open CompiledViews (withReference)
open StatementRegister (width)
open PaddedSimulatorRound (compose)
open RewindCircuit (Rect)
open scoped Kronecker
open private OwfCommit.CompiledViews.flatten_conjugate
  OwfCommit.CompiledViews.branch_flat from OwfCommit.Simulation.CompiledViews
open private OwfCommit.TranscriptBridge.read OwfCommit.TranscriptBridge.read_mul
  OwfCommit.TranscriptBridge.proj from OwfCommit.Transcripts.Simulation.Memory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 560000
set_option maxRecDepth 2900

namespace PrivateChannel

variable {d b e r M : ℕ}

theorem sequence (L : Channel d b) (R : Channel b e) (ρ : Operator (d*r)) :
    (withReference (compose L R) r).apply ρ =
      (withReference R r).apply ((withReference L r).apply ρ) :=
  PaddedSimulatorRound.lift_compose_apply L R r ρ

theorem write (T : Rect d e) (h : Tᴴ * T = 1) (ρ : JointOperator d r) :
    (withReference (isometry T h) r).apply (jointToOperator ρ) =
      let W := T ⊗ₖ (1 : Operator r)
      jointToOperator (W * ρ * Wᴴ) := by
  simp only [Channel.apply,withReference,isometry,Fintype.sum_unique]
  exact (OwfCommit.CompiledViews.flatten_conjugate T ρ).symm

def label (d : ℕ) (a : Fin M) : Channel d (d*M) :=
  isometry (OwfCommit.TranscriptBridge.read d a)ᴴ (by
    rw [Matrix.conjTranspose_conjTranspose,OwfCommit.TranscriptBridge.read_mul,ite_eq_left rfl])

theorem label_apply (a : Fin M) (ρ : JointOperator d r) :
    (withReference (label d a) r).apply (jointToOperator ρ) = jointToOperator (attach a ρ) := by
  rw [label,write]
  simp only [attach,OwfCommit.TranscriptBridge.proj,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose]

theorem run (I : Instrument Unit d) (ρ : JointOperator d r) :
    (withReference (RepeatedChannels.ofInstrument I) r).apply (jointToOperator ρ) =
      jointToOperator (I.branch () ρ) :=
  (OwfCommit.CompiledViews.branch_flat I ρ).symm

end PrivateChannel

open PrivateChannel (label label_apply)

variable {K : ReductionModel} {R : Relation} (D : WitnessPreservingReduction K R)
    (B : Algorithm) (n : ℕ) (x : Message) (d : ℕ) {M : ℕ} (a : Fin M)
    (fit : 2^Nat.clog 2 ((d * width x)*M) = (d * width x)*M)

/-- This channel has no input for a witness or a reference dimension. -/
def privateSimulator : Channel d (d*M) :=
  let j := isometry (CompiledViews.embed x d) (CompiledViews.embed_isometry x d)
  let w := d * width x
  let t := isometry (CircuitSimulatorTrace.pad (w*M)) (pad_gram (w*M))
  let g := D.target n x
  let s := RepeatedChannels.ofInstrument (FrontierCircuit.Simulation.graph B n
    g.vertices g.graph (w*M))
  compose j (compose (label w a) (compose t (compose s
    (compose (unpad fit) (keep d (width x) M)))))

theorem execute_channel (r : ℕ) (ρ : JointOperator d r) :
    (withReference (privateSimulator D B n x d a fit) r).apply (jointToOperator ρ) =
      execute D B n x d r ρ a fit := by
  simp only [privateSimulator,PrivateChannel.sequence,PrivateChannel.write,
    label_apply,PrivateChannel.run]
  rfl

end
end OwfCommit.TranscriptCircuit
