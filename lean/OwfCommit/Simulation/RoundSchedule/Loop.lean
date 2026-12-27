import OwfCommit.Simulation.RoundSchedule.Step
import OwfCommit.Simulation.RoundSchedule.Space

/-! Replay every stored slot with one reusable routine and a polynomial clock.
Length is an explicit input so that a list of zero-width slots is unambiguous. -/
namespace OwfCommit.RoundScheduleLoop

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmScan (wrap project)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open WordAlgorithmFind (Found tag present recover)
open HonestImplementationCases (Bit byTest casesOf defaultCase flag)
open AdaptiveVerifierProgram (History request Program challengeBit)
open AdaptiveVerifierQuery (Phase Query)
open VerifierInputEndpoint (loaded observed)
open VerifierInputLoad (Description gatesOf)
open VerifierInputList (Commands)
open VerifierInputReport (save)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad bytes)
open RoundScheduleControl
open VerifierQueryWire (phase)
open VerifierQueryHistory (Stored)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SimulatorCoinsBits (width)
open GraphWire (frame)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

open RoundScheduleMemory (encode Fields Memory fields store)
open RoundScheduleObserve (answer)
open RoundSchedule (draw schedule)

open VerifierQueryDraw (Available)
open HonestImplementationWire (Implementation)

/-- The offset is independent of the number of bits actually used by a call. -/
theorem section_at {k : ℕ} (hist : List (Bits k)) (i : Fin hist.length) :
    ((bytes hist).drop (i.val*k)).take k = List.ofFn (hist.get i) := by
  have same : bytes hist = bytes (hist.take i.val) ++ bytes (hist.drop i.val) := by
    rw [bytes,bytes,bytes,← List.flatMap_append,List.take_append_drop]
  have length : (bytes (hist.take i.val)).length = i.val*k := by
    rw [RoundSchedulePlan.bytes_length,List.length_take,min_eq_left i.isLt.le]
  rw [same,List.drop_left' length,List.drop_eq_getElem_cons i.isLt]
  exact List.take_left' List.length_ofFn

variable {X : Type} {r n : X → ℕ} {u : X → Word} {J : X → Round}
    {P : BitProtocol} {D : ∀ x, Draw P (J x)}

def state (A : Program) (u : X → Word) (D : ∀ x, Draw P (J x))
    (hist : ∀ x, List (Bits (slot A (J x)))) (x : X) (k : ℕ) :=
  pack k (joinWords (u x) (encode (replay A (D x) ((hist x).take k))))

variable (A : Program) {hist : ∀ x, List (Bits (slot A (J x)))}

theorem time (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) :
    Computes r u (digits fun x => slot A (J x)) :=
  WordAlgorithmMul.fuel input (R.compose (f := J) RoundInputCodeInput.rank scale)
    A.gates.coefficient A.gates.degree

theorem body (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Available r u D)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    (B : Computes r u (fun x => bytes (hist x)))
    (K : Computes r u (digits fun x => (hist x).length))
    (space : Fits (fun i : Range (fun x => (hist x).length) => r i.1)
      (fun i => encode (replay A (D i.1) ((hist i.1).take i.2.val)))) :
    Advances r (fun x => (hist x).length) (state A u D hist) := by
  let a := fun x => (hist x).length
  let p := fun i : Range a => i.1
  let s := fun i : Range a => replay A (D (p i)) ((hist (p i)).take i.2.val)
  let z := fun i : Range a => (hist (p i)).get i.2
  have pairRoom := joinBound (input.restrict p) space
  have room := WordAlgorithmPair.bounded (within (size input K)) pairRoom
  have index := WordAlgorithmPair.head room
  have old := WordAlgorithmPair.tail room
  have U := old.seq (WordAlgorithmSlice.split pairRoom).1
  have S := old.seq (WordAlgorithmSlice.split pairRoom).2
  have w := U.seq ((time (J := J) A input scale R).restrict p)
  have line := U.seq (B.restrict p)
  have Z := (take room (drop room line (times room index w)) w).output
    (w := fun i : Range a => List.ofFn (z i)) (fun i => section_at _ i.2)
  have count := U.seq (N.restrict p)
  have M := RoundScheduleStep.step (s := s) (z := z) A E room (scale.restrict p)
    (U.seq (R.restrict p)) (T.rebase p room U count) S count (U.seq (L.restrict p)) Z
  apply (WordAlgorithmPair.mk room (plus room index (number room 1)) (join room U M)).output
  intro i
  simp only [state,pair,p,s,z,List.take_succ_eq_append_getElem i.2.isLt,replay_append,List.get_eq_getElem]

theorem run (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Available r u D)
    (N : Computes r u (digits fun x => entries (J x).h))
    (L : Computes r u (digits fun x => P.rounds (J x).n))
    (B : Computes r u (fun x => bytes (hist x)))
    (K : Computes r u (digits fun x => (hist x).length))
    (space : Fits (fun i : Range (fun x => (hist x).length) => r i.1)
      (fun i => encode (replay A (D i.1) ((hist i.1).take i.2.val)))) :
    Memory r u (fun x => replay A (D x) (hist x)) := by
  have start := WordAlgorithmPair.mk input (number input 0)
    (join input (identity _ _) (RoundScheduleMemory.initial (J := J) input N))
  have transition := body (hist := hist) A E input scale R T N L B K space
  have go := WordAlgorithmLoop.iterate (state := state A u D hist) input start K transition
  have out : Computes r u (pair (fun x => (hist x).length)
      (fun x => joinWords (u x) (encode (replay A (D x) (hist x))))) := by
    apply go.output
    intro x
    simp [state,pair]
  have packet := out.seq (WordAlgorithmPair.tail (fits_of_computes out input))
  exact packet.seq (WordAlgorithmSlice.split (fits_of_computes packet input)).2

end
end OwfCommit.RoundScheduleLoop
