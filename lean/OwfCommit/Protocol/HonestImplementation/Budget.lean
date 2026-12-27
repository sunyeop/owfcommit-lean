import OwfCommit.Protocol.HonestImplementation.CopyBudget
import OwfCommit.Protocol.HonestImplementation.Next

/-! A common polynomial cap, uniformly over all selected variants and repetitions. -/
namespace OwfCommit.HonestImplementationBudget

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Generic
variable {X : Type} {r n a b : X → ℕ} {u : X → Word} {H : X → Primitives}
    {F : X → Shape} {S : ∀ x, CopySetup (H x) (n x)}

theorem supply : Supply r u (fun _ => line) := by
  intro Y p v N h _ T
  exact plus h T.output (HonestImplementationRules.challenges h T)

theorem poly (input : Fits r u) (D : Traversal r u F) (A : Blueprint r u F)
    (Z : Widths r u S a b) :
    Poly r (fun x => limit (copyFormat (F x) (S x)) (cap (F x))) := by
  have L := fits_of_computes (HonestImplementationOrder.first (g := fun _ => line) input D (supply (r := r) (u := u))) input
  have R₀ := fits_of_computes (HonestImplementationOrder.later (g := fun _ => line) input D (supply (r := r) (u := u))) input
  have G := fits_of_computes (A false) input
  have O := ((const r 2).mul G).add (const r 8)
  have V := ((L.add R₀).add (size input Z.root)).add (size input Z.key)
  exact (((V.add (size input Z.out)).add (size input Z.seed)).add (O.mul G)).add (const r 1)
end Generic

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
theorem singleCopy (input : Fits r u) (N : Computes r u (digits n))
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    let shape := fun x => shapeAt I.wire f (n x) (normal x) ((M).pair (n x) (j x)).1
    Poly r (fun x => limit (copyFormat (shape x) ((A).setup (n x))) (cap (shape x))) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  let i := fun x => ((M).pair (n x) (j x)).1
  have pos := HonestImplementationSlots.position M (j := j) input cal.repetitions J
  have Q := WordAlgorithmWidth.invoke W input N
  have root : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1) :=
    numEq D.widths.root (fun x => congrArg Nat.succ (ProtocolGrid.inputPred_eq I.wire f (n x)))
  have G := HonestImplementationTraverse.scheduled (f := f) C W input N normal (i := i) pos
  have B := HonestImplementationBlueprint.build I.wire f (i := i) input N Q root normal pos
  exact poly input G B D.widths

include hf C W in
theorem uniform :
    ∃ c k : ℕ, ∀ (n : ℕ) (h : ThresholdParameters.output n 0 < n) (j : Fin ((M).count n)),
      let shape := shapeAt I.wire f n h ((M).pair n j).1
      limit (copyFormat shape ((A).setup n)) (cap shape) ≤ c*(n+1)^k := by
  let Y := {i : ℕ // ThresholdParameters.output i 0 < i}
  let m := fun i : Y => i.val
  have h : Fits m (digits m) := fit.mpr (self _)
  have N : Computes m (digits m) (digits m) := identity _ _
  have K := (HonestImplementationPrograms.build f C W h N).count
  have T := singleCopy hf C W (n := fun i => m i.1) (j := fun i => i.2)
    (room h K) (lift h K N) (fun i => i.1.property) (GateArithmeticTable.index h K)
  obtain ⟨c,k,bound⟩ := T
  exact ⟨c,k,fun i ok j => bound ⟨⟨i,ok⟩,j⟩⟩

end OwfCommit.HonestImplementationBudget
