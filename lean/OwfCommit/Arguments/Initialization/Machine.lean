import OwfCommit.Arguments.Initialization.Launch
import OwfCommit.Arguments.Initialization.Controller
import OwfCommit.Arguments.Implementation.Jobs

/-! Supply all sizes, commands and the inert final flag of the first-call
controller on the fixed unary security parameter. -/
namespace OwfCommit.ProverInitializationMachine

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false


open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open ProverInitializationRow (Public vector table packRows Edges whereAt)
open ProverInitializationTape (Tape)
open ProverInitializationPacket (packValue Present)
open ProverInitializationRepeat (Clocked Info)
open GraphAccessBasic (Traces pos edge_pos)
open VerifierInputReport (save)
attribute [local irreducible] ProtocolGrid.schedule

variable {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d) (A : Program R)

local notation "P" => PublicTheorem.protocol I.wire f


variable {X : Type} {r k n j : X → ℕ} {u x c : X → Word} {G : X → GraphInstance}
    {e : ∀ i, Edge (G i).vertices} {t : ∀ i, Commitments (G i).vertices}
    {s : X → Transcript} {h : ∀ i, History (k i)}
    {z : ∀ i, Bits ((PublicTheorem.protocol I.wire f).receiverCoins (n i))}


open OpeningLiveSend (encode graphQuery)
open NPStreamSource (Frame)
open WordAlgorithmFind (tag Found present recover)
open ProverInitializationAllocation (slotWidth prefixSteps rowSteps)
open ProverInitializationPrefix (span before partialRow prior)
open ProverInitializationRound (duration stride)
open SharedOpeningProgram (uniformFamily uniformGenerators uniformGenerator_polynomial)
open SequentialSoundness (logSquaredRounds)
open NPOnlineSchedule (decode)
open UniformDirectedCompiler (Compiler)

variable (front : Compiler R)
local notation "red" => front.toBinary.toReduction


open GateStream (unary)
open ProverInitializationPanel (Shape setup Sized header)
open ProverInitializationSend (first slots steps)
open ProverInitializationController (Callable controller)
open ProverInitializationLaunch (write)
open UniformWordMachine (Machine)
open CoherentSimulationStage (Bounded ComputesPlan)
open RoundSchedulePlan (Plan)
open ArgumentImplementationJobs (unary_room)

variable (key : ProtocolGrid.KeyWire F) (g : FunctionFamily d)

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
  ⟨fun _ h _ a e => ProverInitializationSend.valid red A _ i _ (ProverInitializationAllocation.fits ..) h a e⟩

theorem readTime (input : Fits r u) (N : Computes r u (fun i => unary (n i))) :
    Computes r u (digits n) := by
  apply (prefixLen input N).output
  intro i
  change ones (WordAlgorithmFrame.leading (pack (n i) [])) = _
  rw [WordAlgorithmFrame.leading_pack]

theorem count : Computes id unary (digits id) :=
  readTime (n := id) (unary_room id) (identity _ _)

local notation "S" => shape A front I.wire f
local notation "Q" => plans A front I.wire f

include C W in
theorem sizes : Sized S := by
  have D : Fits id unary := unary_room id
  have M := ProverInitializationAccess.memoryWidth A.toHardware D count
  have L := ProverInitializationLaunch.slot (f := f) C W A front D count
  have T := ProverInitializationLaunch.ticks (f := f) C W A front D count
  exact ⟨D,count,M,L,plus D T (number D 1),number D 0⟩

theorem encodeHeader {T : Shape X} (ok : Sized T) :
    Computes T.n T.u (fun i => header T i) :=
  WordAlgorithmPair.mk ok.fit ok.count (wrap ok.fit (identity _ _))

include hf C W in
theorem control : Callable S Q := by
  intro Y p r u _ h input _ U _ H _
  have N := readTime (n := p) input U
  have R := ProverInitializationLaunch.compile hf C W A front input N H
  exact ⟨R.gates,literal input [false]⟩

include hf C W in
theorem machine : ∃ M : Machine, ∀ i, ComputesPlan (setup S i) M (Q i) :=
  controller S Q (sizes (f := f) C W A front) (control hf C W A front)

end
end OwfCommit.ProverInitializationMachine
