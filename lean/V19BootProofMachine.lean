import V19BootProofLaunch
import V19BootProofController
import V19BridgeProofJobs

/-! Supply all sizes, commands and the inert final flag of the first-call
controller on the fixed unary security parameter. -/
namespace OwfCommit.V19BootProofMachine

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


open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19BootProofRow (Public vector table packRows Edges whereAt)
open V19BootProofTape (Tape)
open V19BootProofPacket (packValue Present)
open V19BootProofRepeat (Clocked Info)
open V19GuardProofBasic (Traces pos edge_pos)
open V19DecodeProofReport (save)
attribute [local irreducible] V19Grid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => V19PublicTheorem.protocol I.wire f


variable {X : Type} {r k n j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {e : ∀ i, Edge (G i).vertices} {t : ∀ i, Commitments (G i).vertices}
    {s : X → Transcript} {h : ∀ i, History (k i)}
    {z : ∀ i, Bits ((V19PublicTheorem.protocol I.wire f).receiverCoins (n i))}


open V19OpeningLiveSend (encode graphQuery)
open V19NPStreamSource (Frame)
open V19RoutineProofFind (tag Found present recover)
open V19BootProofAllocation (slotWidth prefixSteps rowSteps)
open V19BootProofPrefix (span before partialRow prior)
open V19BootProofRound (duration stride)
open V19SharedOpeningProgram (uniformFamily uniformGenerators uniformGenerator_polynomial)
open SequentialSoundness (logSquaredRounds)
open V19NPOnlineSchedule (decode)
open V19UniformDirectedCompiler (Compiler)

variable (front : Compiler R)
local notation "red" => front.toBinary.toReduction


open V19GateStream (unary)
open V19BootProofPanel (Shape setup Sized header)
open V19BootProofSend (first slots steps)
open V19BootProofController (Callable controller)
open V19BootProofLaunch (write)
open V19UniformWordMachine (Machine)
open V19CoherentProofStage (Bounded ComputesPlan)
open V19ScheduleProofPlan (Plan)
open V19BridgeProofJobs (unary_room)

variable (key : V19Grid.KeyWire F) (g : FunctionFamily d)

def shape : Shape ℕ where
  n := id
  u := unary
  p := width A.toHardware
  k := fun i => slots red A i key g
  t := fun i => steps red A i key g
  c := fun _ => 0

def plans (i : ℕ) : Bits ((shape A front key g).c i) →
    Plan (memory A.toHardware i) ((shape A front key g).k i) :=
  fun _ => (first red A i key g).plan

theorem valid (i : ℕ) : Bounded (setup (shape A front key g) i) (plans A front key g i) :=
  ⟨fun _ h _ a e => V19BootProofSend.valid red A _ i _ (V19BootProofAllocation.fits ..) h a e⟩

theorem readTime (input : Fits r u) (N : Computes r u (fun i => unary (n i))) :
    Computes r u (digits n) := by
  apply (prefixLen input N).output
  intro i
  change ones (V19RoutineProofFrame.leading (pack (n i) [])) = _
  rw [V19RoutineProofFrame.leading_pack]

theorem count : Computes id unary (digits id) :=
  readTime (n := id) (unary_room id) (identity _ _)

local notation "S" => shape A front I.wire f
local notation "Q" => plans A front I.wire f

include C W in
theorem sizes : Sized S := by
  have D : Fits id unary := unary_room id
  have M := V19BootProofAccess.memoryWidth A.toHardware D count
  have L := V19BootProofLaunch.slot (f := f) C W A front D count
  have T := V19BootProofLaunch.ticks (f := f) C W A front D count
  exact ⟨D,count,M,L,plus D T (number D 1),number D 0⟩

theorem encodeHeader {T : Shape X} (ok : Sized T) :
    Computes T.n T.u (fun i => header T i) :=
  V19RoutineProofPair.mk ok.fit ok.count (wrap ok.fit (identity _ _))

include hf C W in
theorem control : Callable S Q := by
  intro Y p r u _ h input _ U _ H _
  have N := readTime (n := p) input U
  have R := V19BootProofLaunch.compile hf C W A front input N H
  exact ⟨R.gates,literal input [false]⟩

include hf C W in
theorem machine : ∃ M : Machine, ∀ i, ComputesPlan (setup S i) M (Q i) :=
  controller S Q (sizes (f := f) C W A front) (control hf C W A front)

end
end OwfCommit.V19BootProofMachine
