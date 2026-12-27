import OwfCommit.Machines.WordAlgorithms.Find
import OwfCommit.Protocol.HonestImplementation.Rules
import OwfCommit.Protocol.HonestImplementation.Compress

/-! Serialization and projection of native job queues and completed records. -/
namespace OwfCommit.HonestImplementationJob

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationBits
open WordAlgorithmVector (eqWord)
open WordAlgorithmPredicate
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame
open WordAlgorithmScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open WordAlgorithmFields
open WordAlgorithmTrace (record body item)
open WordAlgorithmHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open WordAlgorithmArray (front)
open WordAlgorithmGather (same every histories)
open HonestImplementationPrefix (entryAt)
open HonestImplementationExecute (Engine provided adapt)
open HonestImplementationPrimitives (Ops)
open WordAlgorithmSequence (Data serial chunk total)
open WordAlgorithmGather (gather)
open HonestImplementationCases (Bit Some byTest casesOf defaultCase flag yes no)
open WordAlgorithmList (collect prefixPart concatenate)
open WordAlgorithmScan (project)
open WordAlgorithmFind (tag Found present recover search)
open HonestImplementationNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open HonestImplementationSpec (Spec)
open HonestImplementationRules (challenges)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open NativeHonestTree (Input)

def spec (N : NodeSpec) := pack N.inputWidth (pack N.outputWidth (ones N.hashWidth))

def arg : Input → Word
  | .source v => false :: v
  | .children ids => true :: serial ones ids

def task (j : Job) := pack j.id (frame (spec j.spec) ++ (frame (List.ofFn j.seed) ++ arg j.input))

def done (d : Done) := pack d.id (TreeOpeningCodec.record d.record)

variable {X : Type} {r n : X → ℕ} {u v : X → Word} {N : X → NodeSpec}
    {j : X → Job} {d : X → Done}

theorem unpack (input : Fits r u) (D : Computes r u (pair n v)) :
    Computes r u (digits n) ∧ Computes r u v := by
  have h := fits_of_computes D input
  exact ⟨D.seq (WordAlgorithmPair.head h),D.seq (WordAlgorithmPair.tail h)⟩

theorem specCode (input : Fits r u) (D : Spec r u N) :
    Computes r u (fun x => spec (N x)) :=
  WordAlgorithmPair.mk input D.input (WordAlgorithmPair.mk input D.output D.hash)

theorem readSpec (input : Fits r u) (D : Computes r u (fun x => spec (N x))) :
    Spec r u N := by
  obtain ⟨A,B⟩ := unpack (n := fun x => (N x).inputWidth)
    (v := pair (fun x => (N x).outputWidth) (digits fun x => (N x).hashWidth)) input D
  obtain ⟨C,E⟩ := unpack (n := fun x => (N x).outputWidth)
    (v := digits fun x => (N x).hashWidth) input B
  exact ⟨A,C,E⟩

structure Task (r : X → ℕ) (u : X → Word) (j : X → Job) : Prop where
  identifier : Computes r u (digits fun x => (j x).id)
  spec : Spec r u (fun x => (j x).spec)
  seed : Computes r u (fun x => List.ofFn (j x).seed)
  source : Computes r u (fun x => arg (j x).input)

theorem Task.assemble (D : Task r u j) (input : Fits r u) :
    Computes r u (fun x => task (j x)) :=
  WordAlgorithmPair.mk input D.identifier (cat input (wrap input (specCode input D.spec))
    (cat input (wrap input D.seed) D.source))

theorem decode (input : Fits r u) (D : Computes r u (fun x => task (j x))) :
    Task r u j := by
  obtain ⟨A,B⟩ := unpack (n := fun x => (j x).id) (v := fun x =>
    frame (spec (j x).spec) ++ (frame (List.ofFn (j x).seed) ++ arg (j x).input)) input D
  obtain ⟨C,E⟩ := project input B
  obtain ⟨L,R⟩ := project input E
  exact ⟨A,readSpec input C,L,R⟩

theorem result (input : Fits r u) (D : Computes r u (fun x => done (d x))) :
    Computes r u (digits fun x => (d x).id) ∧ Node r u (fun x => (d x).record) :=
  unpack (n := fun x => (d x).id) (v := fun x => TreeOpeningCodec.record (d x).record) input D

theorem save (input : Fits r u) (A : Computes r u (digits fun x => (d x).id))
    (N : Node r u (fun x => (d x).record)) : Computes r u (fun x => done (d x)) :=
  WordAlgorithmPair.mk input A N

end OwfCommit.HonestImplementationJob
