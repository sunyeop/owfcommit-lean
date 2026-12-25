import V19HonestProofNext

/-! The verifier of the actual stopped protocol on every history and arbitrary opening words. -/
namespace OwfCommit.V19HonestProofStop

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

def testAt (R : PublicStop.Rule) (n : ℕ) (history t : Transcript) (i : Fin t.length) :=
  let prefixTrace := history ++ t.take i.val
  let pair := t.get i
  R.senderOK n prefixTrace pair.1 && R.replyOK n prefixTrace pair.1 pair.2

theorem scan_eq (R : PublicStop.Rule) (n : ℕ) (history t : Transcript) :
    R.scan n history t = (List.ofFn (testAt R n history t)).all id := by
  induction t generalizing history with
  | nil => simp [PublicStop.Rule.scan]
  | cons pair t ih =>
    obtain ⟨m,v⟩ := pair
    rw [PublicStop.Rule.scan,ih,List.ofFn_succ,List.all_cons]
    unfold testAt
    simp

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => V19Abort.rule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

include hf C W in
theorem valid (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t) :
    Bit r u (fun x => (R).valid (n x) (t x)) := by
  have L := sizeOfTrace input T
  have h := room input L
  let p := fun i : Range (fun x => (t x).length) => i.1
  have J := V19CircuitProofTable.index input L
  have U := (V19RoutineProofPair.tail h).seq (T.restrict p)
  have B := headPart h U J
  have K := lift input L N
  obtain ⟨S,Y⟩ := V19RoutineProofHistory.read (i := fun i => i.2) h U J
  have A₁ := V19HonestProofNext.sender hf C W h K B S
  have A₂ := V19HonestProofNext.reply hf C W h K B (fun i => ((t (p i)).get i.2).1) Y
  have E := every input L (b := fun x => testAt R (n x) [] (t x)) (both h A₁ A₂)
  exact E.output (fun _ => congrArg (fun z => [z]) (scan_eq ..).symm)

include hf C W in
theorem verify (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) :
    Bit r u (fun x => (P).verify (n x) (t x) (b x) (w x)) :=
  both input (valid hf C W input N T) (V19HonestProofVerify.verify hf C W input N T V B)

end OwfCommit.V19HonestProofStop
