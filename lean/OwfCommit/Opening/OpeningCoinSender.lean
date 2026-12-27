import OwfCommit.Opening.OpeningCoinTerminal
import OwfCommit.Opening.OpeningLiveObserver
import OwfCommit.Opening.OpeningAdvantage
import OwfCommit.Opening.ExactOpeningCompiler

/-! Apply the physical draws in the graph reduction to the actual binary
opening tests. Equality concerns the two measured probabilities and
allows the controller to use different internal measurement records. -/
namespace OwfCommit.OpeningCoinSender
open ClassicalInteraction ArgumentReduction ProverInstruments NativeSenderOpening Filter
open SharedOpeningProgram
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (A : Program R) (n : ℕ)
local notation "P" => PublicTheorem.protocol key f
local notation "raw" => UniformOpeningReduction.binarySource D key f A n
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R
local notation "W" => UniformOpeningReduction.widths (d := d) key A n
local notation "workspace" => uniformWorkspace A n
local notation "T" => NPResponseCapacity.register (NPGenerator.install (uniformFamily R) uniformGenerators)
  A P n (NPRowRegister.bounded (NPRowCodec.address (W).codec)
    (NPEncodedProgram.rowWidth (uniformFamily R) D uniformGenerators uniformGenerator_polynomial key f A n W))
  (workspace).responseBits

/-- Run the prover through the selected edge, finish the remaining edges
with physical fair coins, and install the registered coherent opening test. -/
def circuit : Circuit := OpeningCoinTerminal.circuit U A n T D gen len key f

local notation "mem" => (uniformGenerators A n).memory
local notation "boot" => OpeningCoinExecution.source (uniformFamily R) D A P n uniformGenerators uniformGenerator_polynomial

/-- Run the actual prover's gate and observer machines, retaining the
updated graph frame in the externally visible control representation. -/
theorem live_send (j : ℕ) (t : Transcript) (frame : NPStreamSource.Frame Message) (ρ : State mem) :
    (((circuit D key f A n).send j t (some frame)).run ρ).map (OpeningLiveSend.packet n mem) =
      (OpeningLiveObserver.measured A n mem j t frame).run ρ := by
  rw [OpeningLiveObserver.measured_run]
  exact OpeningLiveSend.later A n mem P boot (uniformGenerators A n).initial j t frame ρ

theorem first_send (j : ℕ) (t : Transcript) :
    (((circuit D key f A n).send j t none).run (uniformGenerators A n).initial).map
      (OpeningLiveSend.packet n mem) =
      ((boot).run (uniformGenerators A n).initial).bind fun (o,σ) => o.elim (PMF.pure none) fun frame =>
        (OpeningLiveObserver.measured A n mem j t frame).run σ := by
  simp only [OpeningLiveObserver.measured_run]
  exact OpeningLiveSend.first A n mem P boot (uniformGenerators A n).initial j t

theorem score (b : Bool) :
    OpeningAdvantage.score key f (circuit D key f A n) n b =
      OpeningAdvantage.score key f raw n b := by
  let E := NPBinarySender.encoding U D gen len key f A n W workspace
  have measured := OpeningCoinTerminal.circuit_score U A n T D gen len key f b
  have equivalent := E.score P n (UniformPublicStop.live key f P n) b
  rw [NPStreamFailure.projectiveCircuit_eq] at equivalent
  exact measured.trans equivalent.symm

theorem gap : (test (circuit D key f A n) P n (UniformPublicStop.live key f P n)).signedGap P n =
    NPStreamReduction.expectedGap D (uniformFamily R) uniformGenerators uniformGenerator_polynomial key f A n := by
  have eq : (test (circuit D key f A n) P n (UniformPublicStop.live key f P n)).signedGap P n =
      (test raw P n (UniformPublicStop.live key f P n)).signedGap P n := by
    change OpeningAdvantage.score key f _ n false - OpeningAdvantage.score key f _ n true = _
    rw [score D key f A n false,score D key f A n true]
    rfl
  refine eq.trans (NPBinarySender.gap (uniformFamily R) D uniformGenerators uniformGenerator_polynomial
    key f A n (UniformOpeningReduction.widths (d := d) key A n) (uniformWorkspace A n) ?_ ?_)
  · exact uniformCodecBounds (D := D) key f A n _
      (fun r t m _ _ => HonestReplyWidth.reply_length key f n r t m)
  · exact uniformReachedFits (D := D) key f A n _

/-- A compiler may compare its two terminal acceptance tests against this
physical-coin source. Only the error direction relevant to soundness is used. -/
def Compiles (J : Interpreter) : Prop := ∀ (B : Program R) t, ∃ u : J.Program, ∀ᶠ m in atTop,
      OpeningAdvantage.score key f (circuit D key f B m) m false ≤
        OpeningAdvantage.score key f (J.circuit P u m) m false + inversePower m t ∧
      OpeningAdvantage.score key f (J.circuit P u m) m true ≤
        OpeningAdvantage.score key f (circuit D key f B m) m true + inversePower m t

theorem transfer (J : Interpreter) (acceptance : Compiles D key f J) :
    OpeningAdvantage.FrequentlyTransfers D (uniformFamily R) uniformGenerators uniformGenerator_polynomial J key f := by
  apply OpeningAdvantage.Thresholds.frequentlyTransfers
  apply OpeningAdvantage.Implements.thresholds
  exact OpeningAdvantage.ofAcceptance D (uniformFamily R) uniformGenerators uniformGenerator_polynomial J key f
    (circuit D key f) (fun B => Eventually.of_forall fun m => gap D key f B m) acceptance

end
end OwfCommit.OpeningCoinSender
