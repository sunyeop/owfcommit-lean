import OwfCommit.Protocol.HonestImplementation.Next

/-! The verifier of the actual stopped protocol on every history and arbitrary opening words. -/
namespace OwfCommit.HonestImplementationStop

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
open HonestImplementationCases (Some Bit byTest andThen casesOf defaultCase bindFlag flag yes no)
open HonestImplementationPeek (single)
open TwoPhaseCommitment.CopySetup (Header parseHeader maskKey firstPart secondPart)
open HonestImplementationEnvelope (frontOk headOk key_flag key_read header_flag header_read)
open HonestImplementationHeaders (Widths Fields rebase)
open TreeOpeningCodec (firstEncode treeEncode firstDecode secondDecode)
open HonestImplementationPublic (original root)
open HonestImplementationView (later)
open HonestImplementationCodec (Canonical)
open HonestImplementationStamp (template)
open NativeHonestTree (Shape NodeSpec guardedWire)
open HonestImplementationGuard (Blueprint)
open PublicHashKey IndexedWireHash
open SharedCommitment (Copies)
open HonestImplementationShares (Sound localRead shareAt consistent batch decision)
open HonestImplementationSetup (Ready)
open HonestImplementationPrograms (Calendar)
open HonestImplementationSlots (slot position start)
open HonestImplementationShort (bit_eq)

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

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

include hf C W in
theorem valid (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t) :
    Bit r u (fun x => (R).valid (n x) (t x)) := by
  have L := sizeOfTrace input T
  have h := room input L
  let p := fun i : Range (fun x => (t x).length) => i.1
  have J := GateArithmeticTable.index input L
  have U := (WordAlgorithmPair.tail h).seq (T.restrict p)
  have B := headPart h U J
  have K := lift input L N
  obtain ⟨S,Y⟩ := WordAlgorithmHistory.read (i := fun i => i.2) h U J
  have A₁ := HonestImplementationNext.sender hf C W h K B S
  have A₂ := HonestImplementationNext.reply hf C W h K B (fun i => ((t (p i)).get i.2).1) Y
  have E := every input L (b := fun x => testAt R (n x) [] (t x)) (both h A₁ A₂)
  exact E.output (fun _ => congrArg (fun z => [z]) (scan_eq ..).symm)

include hf C W in
theorem verify (input : Fits r u) (N : Computes r u (digits n)) (T : History r u t)
    (V : Computes r u w) (B : Bit r u b) :
    Bit r u (fun x => (P).verify (n x) (t x) (b x) (w x)) :=
  both input (valid hf C W input N T) (HonestImplementationVerify.verify hf C W input N T V B)

end OwfCommit.HonestImplementationStop
