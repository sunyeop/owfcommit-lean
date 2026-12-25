import V19HonestProofTraffic
import V19HonestProofMachines

/-! Polynomial bounds on all live histories, including arbitrary prefixes of every honest run. -/
namespace OwfCommit.V19HonestProofScale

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
open V19HonestProofRuleBudget (Small phaseSize line guard)
open V19HonestProofCopyBudget (limit)
open V19HonestProofPayload (unitSize cap)
open V19HonestProofOrder (emit Supply)
open V19HonestProofTraverse (Traversal)
open V19Abort (copyFormat shapeAt)
open V19HonestProofTraffic (Width)
open V19HonestProofWire (RunsOn Implementation encode_len)
open V19UniformWordMachine (Machine Result)
open HonestArgumentCost (LocalCosts Polynomial)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.PublicStop.Rule.honest_iterate from PublicStop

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
  have H := V19RoutineProofGather.size_cat (t.take i) (t.drop i)
  rw [List.take_append_drop] at H
  have L := V19RoutineProofGather.size_record (t.drop i)
  omega

def LiveScale (R : PublicStop.Rule) {P : BitProtocol} (D : Scale P) : Prop :=
  ∀ (n : ℕ) (t : Transcript), R.valid n t = true → t.length ≤ P.rounds n →
    (record t).length ≤ D.extent n ∧
    (∀ w, R.senderOK n t w = true → w.length ≤ D.extent n) ∧
    (∀ v w, R.replyOK n t v w = true → w.length ≤ D.extent n)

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

include hf C W in
theorem bounded : ∃ D : Scale P, LiveScale R D := by
  obtain ⟨B,hB,L⟩ := V19HonestProofTraffic.limits hf C W
  have h : Fits id (digits (id : ℕ → ℕ)) := fit.mpr (self _)
  have cal := V19HonestProofPrograms.build f C W h (identity _ _)
  have A₀ : Poly id (P).rounds := size h cal.total
  let e := fun n => (P).rounds n*(4*B n+3)+1+B n
  have E : Poly id e :=
    ((A₀.mul (((const id 4).mul hB).add (const id 3))).add (const id 1)).add hB
  have S (n : ℕ) (t : Transcript) (ok : (R).valid n t = true) (le : t.length ≤ (P).rounds n) :
      (record t).length ≤ e n :=
    (V19HonestProofTraffic.traceSize (L n) ok le).trans (Nat.le_add_right _ _)
  have V (n : ℕ) (b : Bool) (s : Bits ((P).senderCoins n)) (r : Bits ((P).receiverCoins n)) :
      (record ((P).honestTranscript n b s r)).length ≤ e n :=
    S n _ (honest (V19Abort.honestValid I.wire f n b s r)) (length ..).le
  refine ⟨⟨e,E,size h cal.sendCoins,size h cal.recvCoins,A₀,V⟩,?_⟩
  intro n t ok le
  have M₀ : B n ≤ e n := Nat.le_add_left _ _
  exact ⟨S n t ok le,fun w hw => ((L n t).1 w hw).trans M₀,
    fun v w hw => ((L n t).2 v w hw).trans M₀⟩

end OwfCommit.V19HonestProofScale
