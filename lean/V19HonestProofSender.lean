import V19HonestProofCopySender

/-! The scheduled sender and its full vector of disclosures, including the direct mode and public abort. -/
namespace OwfCommit.V19HonestProofSender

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
theorem copiesSend (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x) :
    Computes r u (fun x => (M).sendCopy (n x) (b x) (z x) (t x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have J := V19RoutineProofSum.floor input (sizeOfTrace input P₀) cal.span
  apply V19HonestProofCurrent.select input J cal.count
    (g := fun x j => ((M).selectedCode (n x) j).send ((M).share (n x) (b x) (z x) j)
      ((M).senderTape (n x) (z x) j) ((M).readCopy (n x) (t x) j))
  intro Y p j K
  exact (V19HonestProofCopySender.singleCopy hf C W (n := fun y => n (p y))
    (z := fun y => z (p y)) (j := j) (Poly.restrict input p) (N.restrict p) (P₀.restrict p)
    (Z.restrict p) (B.restrict p) (fun y => normal (p y)) K).1

open private OwfCommit.SharedCommitment.Copies.revealCopies from SharedCommitment

include hf C W in
theorem copiesOpen (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b)
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x) :
    Computes r u (fun x => OwfCommit.SharedCommitment.Copies.revealCopies M (n x)
      (b x) (z x) (t x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  let k := fun x => (M).count (n x)
  let p := fun i : Range k => i.1
  have h := room input cal.count
  have V := V19RoutineProofPair.tail h
  have J := V19CircuitProofTable.index input cal.count
  have E := (V19HonestProofCopySender.singleCopy hf C W (n := fun y => n (p y))
    (z := fun y => z (p y)) (j := fun i => i.2) h (V.seq (N.restrict p))
    (V.seq (P₀.restrict p)) (V.seq (Z.restrict p)) (V.seq (B.restrict p))
    (fun y => normal (p y)) J).2
  let words := fun x (j : Fin (k x)) => ((M).selectedCode (n x) j).reveal
    ((M).share (n x) (b x) (z x) j) ((M).senderTape (n x) (z x) j) ((M).readCopy (n x) (t x) j)
  have A₀ := table (f := fun x j => frame (words x j)) input cal.count (wrap h E)
  exact A₀.output (fun x => (V19RoutineProofFields.fields_eq (words x)).symm)

include hf C W in
theorem send (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b) :
    Computes r u (fun x => (P).send (n x) (b x) (z x) (t x)) := by
  have L := V19HonestProofStop.valid hf C W input N P₀
  have D : Computes r u (fun x => (M).protocol.send (n x) (b x) (z x) (t x)) := by
    apply V19HonestProofCurrent.mode I.wire f input N B
      (w := fun x => (M).sendCopy (n x) (b x) (z x) (t x))
    intro Y p ok
    exact copiesSend hf C W (n := fun y => n (p y)) (z := fun y => z (p y))
      (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (B.restrict p) ok
  exact byBit input L D (literal input [])

include hf C W in
theorem reveal (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (B : Bit r u b) :
    Computes r u (fun x => (P).openBit (n x) (b x) (z x) (t x)) := by
  have L := V19HonestProofStop.valid hf C W input N P₀
  have D : Computes r u (fun x => (M).protocol.openBit (n x) (b x) (z x) (t x)) := by
    apply V19HonestProofCurrent.mode I.wire f input N (literal input [])
      (w := fun x => OwfCommit.SharedCommitment.Copies.revealCopies M (n x) (b x) (z x) (t x))
    intro Y p ok
    exact copiesOpen hf C W (n := fun y => n (p y)) (z := fun y => z (p y))
      (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (B.restrict p) ok
  exact byBit input L D (literal input [])

end OwfCommit.V19HonestProofSender
