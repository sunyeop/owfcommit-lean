import V19DecodeProofSource
import V19DecodeProofReport
import V19RoundProofInput

/-! Uniform classical controllers for the input-sized verifier. All public sizes and every admission test are computed from ordinary words. -/
namespace OwfCommit.V19DecodeProofEndpoint

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
open V19DecodeProofWalk (Steps Cursor piece next walk read)
open GraphWire (frame)
open V19DecodeProofList (Commands)
open V19DecodeProofBlock (candidate Fields)
open V19SharedOpeningProgram (Hardware adaptive)
open V19AdaptiveVerifierProgram (Program load measure)
open V19RoutineProofTotal (output)
open V19InputSizedVerifier (reclock)
open V19DecodeProofLoad (Description env enabled gatesOf)
open V19DecodeProofReport (save)
open V19RejectProofSession (Supported)
open V19AdaptiveVerifierQuery (Query)
open GuessCircuitCost (Round)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev loaded (A : Program) (t : Query) := load (reclock A t.round.size) t

abbrev observed (A : Program) (t : Query) {w : V19SharedOpening.Word t.round.d t.round.d}
    (i : Fin (2^w.env)) := (measure (reclock A t.round.size) t w).report i

theorem no_load (A : Program) (t : Query) (bad : ¬ Supported A t.round) : loaded A t = none := by
  cases t with
  | mk J h s ph => exact V19RejectProofSession.refused bad ⟨h,s⟩ ph

variable {X : Type} {r n q : X → ℕ} {u v w : X → Word}
variable {t : X → Query}

theorem controller (A : Program) (input : Fits r u)
    (bound : Poly r (fun x => (t x).round.size))
    (R : Computes r u (fun x => V19RoundInput.input (t x).round))
    (T : Computes r u (fun x => (t x).encode)) :
    Description r u (fun x => loaded A (t x)) := by
  let J := fun x => (t x).round
  let good := fun x => Supported A (J x)
  let p := fun x : Subtype good => x.val
  let y := fun x : {x // ¬good x} => x.val
  have g := R.compose (f := J) (V19RoundProofInput.gate A) bound
  have size := R.compose (f := J) V19RoundProofInput.rank bound
  have width := R.compose (f := J) V19RoundProofInput.qubits bound
  have pos : Description (fun x => r (p x)) (fun x => u (p x)) (fun x => loaded A (t (p x))) := by
    simp only [loaded,V19InputSizedVerifier.load_eq]
    exact V19DecodeProofLoad.describe A (input.restrict p) (T.restrict p) (size.restrict p)
      (d := fun x => (J (p x)).d) (fun x => x.property.1) (width.restrict p)
  have neg (i : {x // ¬good x}) : loaded A (t (y i)) = none := no_load A _ i.property
  refine ⟨branch input g pos.ready ?_,branch input g pos.space ?_,branch input g pos.steps ?_⟩
  · exact (literal (input.restrict y) [false]).output (fun i => congrArg (fun w => [enabled w]) (neg i).symm)
  · exact (literal (input.restrict y) []).output (fun i => congrArg (fun w => ones (env w)) (neg i).symm)
  · exact (literal (input.restrict y) [false]).output (fun i => congrArg (fun w => serial encodeStep (gatesOf w)) (neg i).symm)

theorem report_eq (A : Program) (q : Query) (W : V19SharedOpening.Word q.round.d q.round.d)
    (i : Fin (2^W.env)) :
    observed A q (w := W) i = V19SharedOpening.report (V19UniformSender.observer A)
      q.round.size (true::q.encode) i := by
  have eq (M : Machine) (n : ℕ) (v : Word) :
      (V19SharedOpening.observe M n v).val = output (M.run n v) := by
    unfold V19SharedOpening.observe
    split <;> simp_all only [output] <;> rfl
  change V19SharedOpening.report (V19UniformSender.observer (reclock A q.round.size))
    q.round.n (true::q.encode) i = _
  simp only [V19SharedOpening.report,eq,V19InputSizedVerifier.observer_run]

theorem observer (A : Program) (input : Fits r u)
    (bound : Poly r (fun x => (t x).round.size))
    (R : Computes r u (fun x => V19RoundInput.input (t x).round))
    (T : Computes r u (fun x => (t x).encode))
    (W : ∀ x, V19SharedOpening.Word (t x).round.d (t x).round.d)
    (i : ∀ x, Fin (2^(W x).env))
    (B : Computes r u (fun x => List.ofFn ((basis (W x).env).symm (i x)))) :
    Computes r u (fun x => save (observed A (t x) (w := W x) (i x))) := by
  have n := R.compose (f := fun x => (t x).round) V19RoundProofInput.rank bound
  have a := V19DecodeProofReport.label input (V19UniformSender.observer A)
    (cat input (literal input [true]) T) n (i := i) B
  exact a.output fun x => congrArg save (report_eq A (t x) (W x) (i x)).symm

end

end OwfCommit.V19DecodeProofEndpoint
