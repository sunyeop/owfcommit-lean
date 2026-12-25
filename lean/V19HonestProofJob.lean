import V19RoutineProofFind
import V19HonestProofRules
import V19HonestProofCompress

/-! Serialization and projection of native job queues and completed records. -/
namespace OwfCommit.V19HonestProofJob

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofBits
open V19RoutineProofVector (eqWord)
open V19RoutineProofPredicate
open V19HashProofValid (sized of_sized)
open GraphWire (readUnary takeExact parseFrame frame)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame
open V19RoutineProofScan (skip past scan wrap field)
open GraphWire (encodeVector parseVector)
open V19RoutineProofFields
open V19RoutineProofTrace (record body item)
open V19RoutineProofHistory (History sizeOfTrace content make headPart tailPart singleton concat)
open V19RoutineProofArray (front)
open V19RoutineProofGather (same every histories)
open V19HonestProofPrefix (entryAt)
open V19HonestProofExecute (Engine provided adapt)
open V19HonestProofPrimitives (Ops)
open V19RoutineProofSequence (Data serial chunk total)
open V19RoutineProofGather (gather)
open V19HonestProofCases (Bit Some byTest casesOf defaultCase flag yes no)
open V19RoutineProofList (collect prefixPart concatenate)
open V19RoutineProofScan (project)
open V19RoutineProofFind (tag Found present recover search)
open V19HonestProofNode (Node makeNode)
open NativeHonestTree (Job Done NodeSpec Progress PhaseResult)
open V19HonestProofSpec (Spec)
open V19HonestProofRules (challenges)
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
  exact ⟨D.seq (V19RoutineProofPair.head h),D.seq (V19RoutineProofPair.tail h)⟩

theorem specCode (input : Fits r u) (D : Spec r u N) :
    Computes r u (fun x => spec (N x)) :=
  V19RoutineProofPair.mk input D.input (V19RoutineProofPair.mk input D.output D.hash)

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
  V19RoutineProofPair.mk input D.identifier (cat input (wrap input (specCode input D.spec))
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
  V19RoutineProofPair.mk input A N

end OwfCommit.V19HonestProofJob
