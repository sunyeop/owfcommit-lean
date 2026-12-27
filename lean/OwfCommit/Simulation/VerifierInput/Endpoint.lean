import OwfCommit.Simulation.VerifierInput.Source
import OwfCommit.Simulation.VerifierInput.Report
import OwfCommit.Simulation.RoundInput.Input

/-! Uniform classical controllers for the input-sized verifier. All public sizes and every admission test are computed from ordinary words. -/
namespace OwfCommit.VerifierInputEndpoint

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
open VerifierInputWalk (Steps Cursor piece next walk read)
open GraphWire (frame)
open VerifierInputList (Commands)
open VerifierInputBlock (candidate Fields)
open SharedOpeningProgram (Hardware adaptive)
open AdaptiveVerifierProgram (Program load measure)
open WordAlgorithmTotal (output)
open InputSizedVerifier (reclock)
open VerifierInputLoad (Description env enabled gatesOf)
open VerifierInputReport (save)
open RejectedRoundSession (Supported)
open AdaptiveVerifierQuery (Query)
open GuessCircuitCost (Round)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev loaded (A : Program) (t : Query) := load (reclock A t.round.size) t

abbrev observed (A : Program) (t : Query) {w : SharedOpening.Word t.round.d t.round.d}
    (i : Fin (2^w.env)) := (measure (reclock A t.round.size) t w).report i

theorem no_load (A : Program) (t : Query) (bad : ¬ Supported A t.round) : loaded A t = none := by
  cases t with
  | mk J h s ph => exact RejectedRoundSession.refused bad ⟨h,s⟩ ph

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}
variable {t : X → Query}

theorem controller (A : Program) (input : Fits r u)
    (bound : Poly r (fun x => (t x).round.size))
    (R : Computes r u (fun x => RoundInput.input (t x).round))
    (T : Computes r u (fun x => (t x).encode)) :
    Description r u (fun x => loaded A (t x)) := by
  let J := fun x => (t x).round
  let good := fun x => Supported A (J x)
  let p := fun x : Subtype good => x.val
  let y := fun x : {x // ¬good x} => x.val
  have g := R.compose (f := J) (RoundInputCodeInput.gate A) bound
  have size := R.compose (f := J) RoundInputCodeInput.rank bound
  have width := R.compose (f := J) RoundInputCodeInput.qubits bound
  have pos : Description (fun x => r (p x)) (fun x => u (p x)) (fun x => loaded A (t (p x))) := by
    simp only [loaded,InputSizedVerifier.load_eq]
    exact VerifierInputLoad.describe A (input.restrict p) (T.restrict p) (size.restrict p)
      (d := fun x => (J (p x)).d) (fun x => x.property.1) (width.restrict p)
  have neg (i : {x // ¬good x}) : loaded A (t (y i)) = none := no_load A _ i.property
  refine ⟨branch input g pos.ready ?_,branch input g pos.space ?_,branch input g pos.steps ?_⟩
  · exact (literal (input.restrict y) [false]).output (fun i => congrArg (fun w => [enabled w]) (neg i).symm)
  · exact (literal (input.restrict y) []).output (fun i => congrArg (fun w => ones (env w)) (neg i).symm)
  · exact (literal (input.restrict y) [false]).output (fun i => congrArg (fun w => serial encodeStep (gatesOf w)) (neg i).symm)

theorem report_eq (A : Program) (q : Query) (W : SharedOpening.Word q.round.d q.round.d)
    (i : Fin (2^W.env)) :
    observed A q (w := W) i = SharedOpening.report (SenderMachine.observer A)
      q.round.size (true::q.encode) i := by
  have eq (M : Machine) (n : ℕ) (v : Word) :
      (SharedOpening.observe M n v).val = output (M.run n v) := by
    unfold SharedOpening.observe
    split <;> simp_all only [output] <;> rfl
  change SharedOpening.report (SenderMachine.observer (reclock A q.round.size))
    q.round.n (true::q.encode) i = _
  simp only [SharedOpening.report,eq,InputSizedVerifier.observer_run]

theorem observer (A : Program) (input : Fits r u)
    (bound : Poly r (fun x => (t x).round.size))
    (R : Computes r u (fun x => RoundInput.input (t x).round))
    (T : Computes r u (fun x => (t x).encode))
    (W : ∀ x, SharedOpening.Word (t x).round.d (t x).round.d)
    (i : ∀ x, Fin (2^(W x).env))
    (B : Computes r u (fun x => List.ofFn ((basis (W x).env).symm (i x)))) :
    Computes r u (fun x => save (observed A (t x) (w := W x) (i x))) := by
  have n := R.compose (f := fun x => (t x).round) RoundInputCodeInput.rank bound
  have a := VerifierInputReport.label input (SenderMachine.observer A)
    (cat input (literal input [true]) T) n (i := i) B
  exact a.output fun x => congrArg save (report_eq A (t x) (W x) (i x)).symm

end

end OwfCommit.VerifierInputEndpoint
