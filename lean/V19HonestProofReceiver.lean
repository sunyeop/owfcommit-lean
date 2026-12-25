import V19HonestProofCurrent
import V19HonestProofVerifier

/-! One finite receiver machine for the full public protocol, with arbitrary history and sender message. -/
namespace OwfCommit.V19HonestProofReceiver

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
set_option maxHeartbeats 500000
set_option maxRecDepth 2300
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => V19Grid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => V19Abort.rule I.wire f
local notation "P" => V19PublicTheorem.protocol I.wire f

attribute [local irreducible] V19Grid.schedule
variable {z : ∀ x, Bits ((V19Grid.schedule I.wire f).copies.receiverCoins (n x))}

include hf C W in
theorem singleCopy (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u w)
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    Computes r u (fun x => ((M).selectedCode (n x) (j x)).reply
      ((M).receiverTape (n x) (z x) (j x)) ((M).readCopy (n x) (t x) (j x)) (w x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  have L := V19HonestProofSlots.history M (j := j) input P₀ cal.span J
  have K := V19HonestProofBlocks.receiver M (n := n) (i := j) (z := z) input Z cal.recvWidth J
  have pos := V19HonestProofSlots.position M (j := j) input cal.repetitions J
  have B := V19HonestProofTraverse.scheduled (f := f) C W input N normal
    (i := fun x => ((M).pair (n x) (j x)).1) pos
  have Cert := fun x => V19HonestProofResponse.scheduled I.wire f (n x) (normal x)
    ((M).pair (n x) (j x)).1 ((M).pair (n x) (j x)).2
  exact V19HonestProofReplyWire.reply (S := fun x => (A).setup (n x)) (d := fun x => (A).treeReceiver (n x)) (z := fun x => (M).receiverTape (n x) (z x) (j x))
    input D ⟨⟨_,B,Cert⟩⟩ K L V

include hf C W in
theorem copiesReply (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u w)
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x) :
    Computes r u (fun x => (M).replyCopy (n x) (z x) (t x) (w x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have J := V19RoutineProofSum.floor input (sizeOfTrace input P₀) cal.span
  apply V19HonestProofCurrent.select input J cal.count
    (g := fun x j => ((M).selectedCode (n x) j).reply ((M).receiverTape (n x) (z x) j)
      ((M).readCopy (n x) (t x) j) (w x))
  intro Y p j K
  exact singleCopy hf C W (n := fun y => n (p y)) (z := fun y => z (p y)) (j := j)
    (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (V.restrict p)
    (fun y => normal (p y)) K

include hf C W in
theorem reply (input : Fits r u) (N : Computes r u (digits n)) (P₀ : History r u t)
    (Z : Computes r u (fun x => List.ofFn (z x))) (V : Computes r u w) :
    Computes r u (fun x => (P).reply (n x) (z x) (t x) (w x)) := by
  have L := V19HonestProofStop.valid hf C W input N P₀
  have E := V19HonestProofNext.sender hf C W input N P₀ V
  have B : Computes r u (fun x => (M).protocol.reply (n x) (z x) (t x) (w x)) := by
    apply V19HonestProofCurrent.mode I.wire f input N (literal input [])
      (w := fun x => (M).replyCopy (n x) (z x) (t x) (w x))
    intro Y p good
    exact copiesReply hf C W (n := fun y => n (p y)) (z := fun y => z (p y))
      (Poly.restrict input p) (N.restrict p) (P₀.restrict p) (Z.restrict p) (V.restrict p) good
  exact byBit input (both input L E) B (literal input [])

structure Query (protocol : BitProtocol) where
  n : ℕ
  t : Transcript
  z : Bits (protocol.receiverCoins n)
  w : Word

include hf C W in
theorem receiver : ∃ Q : V19UniformWordMachine.Machine, V19HonestProofWire.Replies P Q := by
  let v := fun q : Query P => (P).reply q.n q.z q.t q.w
  have D : ∀ {r : Query P → ℕ} {u : Query P → Word},
      V19HonestProofWire.Input r u Query.n Query.t (fun _ => false)
        (fun q => List.ofFn q.z) Query.w → Computes r u v := by
    intro r u K
    exact reply hf C W (z := fun q => q.z) K.fit K.security K.trace K.tape K.argument
  obtain ⟨Q,ok⟩ := V19HonestProofWire.compile D
  exact ⟨Q,fun n z t w => ok ⟨n,t,z,w⟩⟩

end OwfCommit.V19HonestProofReceiver
