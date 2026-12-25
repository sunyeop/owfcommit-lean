import V19BootProofRepeat
import V19BootProofCoins
import V19DrawProofInitCommands

/-! The script operations are issued by the finite stack machine. The
spectator register is addressed by its width and never written in unary
as a dimension. -/
namespace OwfCommit.V19BootProofAccess

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit byTest casesOf defaultCase)
open V19HonestProofBits (len)
open V19BootProofScript (History Script readout)
open V19ScheduleProofPlan (bytes bytes_length)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (instructions gatesOf)
open V19FiniteGateSet (basis)
open V19SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open V19UniformSender (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19BootProofTape (Tape)
open V19BootProofRepeat (Info)
open V19DecodeProofField (unary)
open V19BootProofChannel (channel start)
open V19BootProofCoins (fair bit coin)
open V19DecodeProofReport (save)
open V19SharedOpeningProgram (adaptive)

variable {X : Type} {r p n k e : X → ℕ} {u : X → Word} {h : ∀ x, History (k x)}

theorem tape (input : Fits r u) (P : Computes r u (digits p)) (E : Computes r u (digits e))
    (H : Tape r u h) :
    Info r u (fun _ => List.ofFn) (fun x => fair (p x) (k x) (e x)) h := by
  constructor
  · have Q := plus input P E
    apply (V19DrawProofInitCommands.commands input Q P (literal input []) E).output
    intro x
    change serial V19GateStream.encodeStep _ =
      serial V19GateStream.encodeStep (instructions (coin (p x) (e x)))
    rw [coin,instructions,V19BridgeProofBlock.word]
    simp only [V19DecodeProofLoad.cast_raw]
    rfl
  · exact H.read input E

theorem challenge (input : Fits r u) (P : Computes r u (digits p)) (H : Tape r u h) :
    Info r u (fun _ b => [b]) (fun x => bit (p x) (k x)) h := by
  have info := tape input P (number input 1) H
  refine ⟨info.gates,info.value.output ?_⟩
  intro x
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

variable (A : Hardware) {q : X → Query}

theorem source (input : Fits r u) (N : Computes r u (digits n)) (H : Tape r u h) :
    Info r u (fun _ => V19NPGenerator.statement) (fun x => start A (n x) (k x)) h := by
  obtain ⟨_,E,W⟩ := V19DecodeProofSource.source input A N
  have V := cat input (literal input [true,false,false]) (unary input N)
  refine ⟨W,?_⟩
  apply (V19DecodeProofReport.observed input (guarded A.observer) (cat input V (H.read input E)) N).output
  intro x
  exact (V19SharedOpening.statementOutput_value _ _ _).symm

theorem memoryWidth (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => width A (n x)) := (V19DecodeProofSource.source input A N).1

theorem send (input : Fits r u) (N : Computes r u (digits n)) (Q : Computes r u (fun x => (q x).encode))
    (H : Tape r u h) : Info r u (fun _ => save) (fun x => channel A (n x) (k x) (q x)) h := by
  let d := fun x => memory A (n x)
  let W := fun x => adaptivePhysical A (n x) (d x) (q x)
  have dim (x) : Nat.clog 2 (d x) = width A (n x) := Nat.clog_pow _ _ Nat.one_lt_two
  have L := V19DecodeProofLoad.describe A input Q N (d := d) (fun x => by rw [dim])
    (numEq (memoryWidth A input N) (fun x => (dim x).symm))
  have E : Computes r u (digits fun x => (W x).1.env) := by
    apply numEq L.space
    intro x
    unfold W adaptivePhysical
    cases adaptive A (n x) (d x) (q x).encode <;> rfl
  have V : Computes r u (fun x => (W x).2) := by
    apply (byBit input L.ready (cat input (literal input [true]) Q) (literal input [false])).output
    intro x
    unfold W adaptivePhysical
    cases adaptive A (n x) (d x) (q x).encode <;> rfl
  refine ⟨?_,V19DecodeProofReport.label (q := fun x => (W x).1.env)
    (i := fun x => readout (W x).1.env (h x)) input (guarded A.observer) V N (H.read input E)⟩
  apply L.steps.output
  intro x
  change serial V19GateStream.encodeStep (gatesOf (adaptive A (n x) (d x) (q x).encode)) =
    serial V19GateStream.encodeStep (instructions (W x).1)
  unfold W adaptivePhysical
  cases adaptive A (n x) (d x) (q x).encode <;> rfl

end
end OwfCommit.V19BootProofAccess
