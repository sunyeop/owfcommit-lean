import V19HonestProofCopyBudget
import V19HonestProofNext

/-! A common polynomial cap, uniformly over all selected variants and repetitions. -/
namespace OwfCommit.V19HonestProofBudget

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section Generic
variable {X : Type} {r n a b : X → ℕ} {u : X → Word} {H : X → Primitives}
    {F : X → Shape} {S : ∀ x, CopySetup (H x) (n x)}

theorem supply : Supply r u (fun _ => line) := by
  intro Y p v N h _ T
  exact plus h T.output (V19HonestProofRules.challenges h T)

theorem poly (input : Fits r u) (D : Traversal r u F) (A : Blueprint r u F)
    (Z : Widths r u S a b) :
    Poly r (fun x => limit (copyFormat (F x) (S x)) (cap (F x))) := by
  have L := fits_of_computes (V19HonestProofOrder.first (g := fun _ => line) input D (supply (r := r) (u := u))) input
  have R₀ := fits_of_computes (V19HonestProofOrder.later (g := fun _ => line) input D (supply (r := r) (u := u))) input
  have G := fits_of_computes (A false) input
  have O := ((const r 2).mul G).add (const r 8)
  have V := ((L.add R₀).add (size input Z.root)).add (size input Z.key)
  exact (((V.add (size input Z.out)).add (size input Z.seed)).add (O.mul G)).add (const r 1)
end Generic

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
theorem singleCopy (input : Fits r u) (N : Computes r u (digits n))
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {j : ∀ x, Fin ((M).count (n x))}
    (J : Computes r u (digits fun x => (j x).val)) :
    let shape := fun x => shapeAt I.wire f (n x) (normal x) ((M).pair (n x) (j x)).1
    Poly r (fun x => limit (copyFormat (shape x) ((A).setup (n x))) (cap (shape x))) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have D := slot hf C W (j := j) input N normal J
  let i := fun x => ((M).pair (n x) (j x)).1
  have pos := V19HonestProofSlots.position M (j := j) input cal.repetitions J
  have Q := V19RoutineProofWidth.invoke W input N
  have root : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1) :=
    numEq D.widths.root (fun x => congrArg Nat.succ (V19Grid.inputPred_eq I.wire f (n x)))
  have G := V19HonestProofTraverse.scheduled (f := f) C W input N normal (i := i) pos
  have B := V19HonestProofBlueprint.build I.wire f (i := i) input N Q root normal pos
  exact poly input G B D.widths

include hf C W in
theorem uniform :
    ∃ c k : ℕ, ∀ (n : ℕ) (h : V19Parameters.output n 0 < n) (j : Fin ((M).count n)),
      let shape := shapeAt I.wire f n h ((M).pair n j).1
      limit (copyFormat shape ((A).setup n)) (cap shape) ≤ c*(n+1)^k := by
  let Y := {i : ℕ // V19Parameters.output i 0 < i}
  let m := fun i : Y => i.val
  have h : Fits m (digits m) := fit.mpr (self _)
  have N : Computes m (digits m) (digits m) := identity _ _
  have K := (V19HonestProofPrograms.build f C W h N).count
  have T := singleCopy hf C W (n := fun i => m i.1) (j := fun i => i.2)
    (room h K) (lift h K N) (fun i => i.1.property) (V19CircuitProofTable.index h K)
  obtain ⟨c,k,bound⟩ := T
  exact ⟨c,k,fun i ok j => bound ⟨⟨i,ok⟩,j⟩⟩

end OwfCommit.V19HonestProofBudget
