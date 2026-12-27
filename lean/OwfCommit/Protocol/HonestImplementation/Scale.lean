import OwfCommit.Protocol.HonestImplementation.Traffic
import OwfCommit.Protocol.HonestImplementation.Machines

/-! Polynomial bounds on all live histories, including arbitrary prefixes of every honest run. -/
namespace OwfCommit.HonestImplementationScale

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
open HonestImplementationRuleBudget (Small phaseSize line guard)
open HonestImplementationCopyBudget (limit)
open HonestImplementationPayload (unitSize cap)
open HonestImplementationOrder (emit Supply)
open HonestImplementationTraverse (Traversal)
open ExchangeGrammar (copyFormat shapeAt)
open HonestImplementationTraffic (Width)
open HonestImplementationWire (RunsOn Implementation encode_len)
open UniformWordMachine (Machine Result)
open HonestArgumentCost (LocalCosts Polynomial)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicStop.Rule.honest_iterate from OwfCommit.Commitment.PublicStop

structure Scale (P : BitProtocol) where
  extent : ℕ → ℕ
  polynomial : Poly id extent
  sender : Poly id P.senderCoins
  receiver : Poly id P.receiverCoins
  rounds : Poly id P.rounds
  history : ∀ n b s r, (record (P.honestTranscript n b s r)).length ≤ extent n

theorem length (P : BitProtocol) (n : ℕ) (b : Bool) (s : Bits (P.senderCoins n))
    (r : Bits (P.receiverCoins n)) : (P.honestTranscript n b s r).length = P.rounds n := by
  unfold BitProtocol.honestTranscript
  generalize P.rounds n = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [List.length_append,ih,List.length_cons,List.length_nil]

theorem honest {R : PublicStop.Rule} {P : BitProtocol} {n : ℕ} {b : Bool}
    {s : Bits (P.senderCoins n)} {r : Bits (P.receiverCoins n)}
    (ok : R.valid n (P.honestTranscript n b s r) = true) :
    R.valid n ((R.protocol P).honestTranscript n b s r) = true := by
  have E : (R.protocol P).honestTranscript n b s r = P.honestTranscript n b s r :=
    OwfCommit.PublicStop.Rule.honest_iterate R P n b s r _ ok
  rw [E]
  exact ok

theorem Scale.prefixLength {P : BitProtocol} (D : Scale P) (n : ℕ) (b : Bool)
    (s : Bits (P.senderCoins n)) (r : Bits (P.receiverCoins n)) (i : ℕ) :
    (record ((P.honestTranscript n b s r).take i)).length ≤ D.extent n := by
  apply le_trans _ (D.history n b s r)
  generalize P.honestTranscript n b s r = t
  have H := WordAlgorithmGather.size_cat (t.take i) (t.drop i)
  rw [List.take_append_drop] at H
  have L := WordAlgorithmGather.size_record (t.drop i)
  omega

def LiveScale (R : PublicStop.Rule) {P : BitProtocol} (D : Scale P) : Prop :=
  ∀ (n : ℕ) (t : Transcript), R.valid n t = true → t.length ≤ P.rounds n →
    (record t).length ≤ D.extent n ∧
    (∀ w, R.senderOK n t w = true → w.length ≤ D.extent n) ∧
    (∀ v w, R.replyOK n t v w = true → w.length ≤ D.extent n)

set_option maxRecDepth 2300


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {X : Type} {r n : X → ℕ} {u v w : X → Word} {t : X → Transcript} {b : X → Bool}

local notation "A" => ProtocolGrid.schedule I.wire f
local notation "M" => (A).copies

variable (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d)


local notation "R" => ExchangeGrammar.rule I.wire f
local notation "P" => PublicTheorem.protocol I.wire f

attribute [local irreducible] ProtocolGrid.schedule

include hf C W in
theorem bounded : ∃ D : Scale P, LiveScale R D := by
  obtain ⟨B,hB,L⟩ := HonestImplementationTraffic.limits hf C W
  have h : Fits id (digits (id : ℕ → ℕ)) := fit.mpr (self _)
  have cal := HonestImplementationPrograms.build f C W h (identity _ _)
  have A₀ : Poly id (P).rounds := size h cal.total
  let e := fun n => (P).rounds n*(4*B n+3)+1+B n
  have E : Poly id e :=
    ((A₀.mul (((const id 4).mul hB).add (const id 3))).add (const id 1)).add hB
  have S (n : ℕ) (t : Transcript) (ok : (R).valid n t = true) (le : t.length ≤ (P).rounds n) :
      (record t).length ≤ e n :=
    (HonestImplementationTraffic.traceSize (L n) ok le).trans (Nat.le_add_right _ _)
  have V (n : ℕ) (b : Bool) (s : Bits ((P).senderCoins n)) (r : Bits ((P).receiverCoins n)) :
      (record ((P).honestTranscript n b s r)).length ≤ e n :=
    S n _ (honest (ExchangeGrammar.honestValid I.wire f n b s r)) (length ..).le
  refine ⟨⟨e,E,size h cal.sendCoins,size h cal.recvCoins,A₀,V⟩,?_⟩
  intro n t ok le
  have M₀ : B n ≤ e n := Nat.le_add_left _ _
  exact ⟨S n t ok le,fun w hw => ((L n t).1 w hw).trans M₀,
    fun v w hw => ((L n t).2 v w hw).trans M₀⟩

end OwfCommit.HonestImplementationScale
