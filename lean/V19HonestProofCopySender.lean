import V19HonestProofReceiver
import V19HonestProofRevealWire

/-! Compute the sender's local messages and opening for a variable grid entry and repetition. -/
namespace OwfCommit.V19HonestProofCopySender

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
open V19HonestProofCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open V19HonestProofPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open V19HonestProofEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open V19HonestProofHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open V19HonestProofPublic (original root)
open V19HonestProofView (later)
open V19HonestProofCodec (Canonical)
open V19HonestProofStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open V19HonestProofGuard (Blueprint)
open V19PublicKey V19IndexedWireHash
open SharedCommitment (Copies)
open V19HonestProofShares (Sound localRead shareAt consistent batch decision)
open V19HonestProofSetup (Ready)
open V19HonestProofPrograms (Calendar)
open V19HonestProofSlots (slot position start)
open V19HonestProofShort (bit_eq)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2300


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => V19Abort.rule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

attribute [local irreducible] V19Grid.schedule
variable {z : ∀ x, Bits ((V19Grid.schedule I.wire f).copies.senderCoins (n x))}

include hf C W in
theorem singleCopy (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => ((M).selectedCode (n x) (j x)).send
      ((M).share (n x) (b x) (z x) (j x))
      ((M).senderTape (n x) (z x) (j x)) ((M).readCopy (n x) (t x) (j x))) ∧
    Computes r u (fun x => ((M).selectedCode (n x) (j x)).reveal
      ((M).share (n x) (b x) (z x) (j x))
      ((M).senderTape (n x) (z x) (j x)) ((M).readCopy (n x) (t x) (j x))) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := V19HonestProofSlots.history M (j := j) input P₀ cal.span J
  obtain ⟨K,U⟩ := V19HonestProofBlocks.sender M (n := n) (i := j) (z := z) input Z B
    cal.components cal.repetitions cal.sendWidth J
  let i := fun x => ((M).pair (n x) (j x)).1
  have pos := V19HonestProofSlots.position M (j := j) input cal.repetitions J
  have Q := V19RoutineProofWidth.invoke W input N
  have root : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1) :=
    numEq D.widths.root (fun x => congrArg Nat.succ (V19Grid.inputPred_eq I.wire f (n x)))
  have G := V19HonestProofTileGrid.build I.wire f (i := i) input N Q root normal pos
  have Cert := fun x => V19HonestProofAdapt.scheduled I.wire f (n x) (normal x)
    (i x) ((M).pair (n x) (j x)).2
  let coins := fun x => (M).senderTape (n x) (z x) (j x)
  obtain ⟨_,_,R₀⟩ := V19HonestProofSplit.sender (S := fun x => (A).setup (n x))
    (s := fun x => (A).treeSender (n x)) (v := coins) input D.widths K
  have R₁ := V19HonestProofLoaded.load (z := fun x => ((A).setup (n x)).senderTreeTape (coins x))
    input D.engine N (maximum input N Q) cal.root G Cert R₀
  exact V19HonestProofRevealWire.copy (S := fun x => (A).setup (n x))
    (s := fun x => (A).treeSender (n x)) (z := coins) input D R₁ L U K

end OwfCommit.V19HonestProofCopySender
