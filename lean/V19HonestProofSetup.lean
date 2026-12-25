import V19HonestProofBlueprint

/-! The exact validator resources for an arbitrary component, inherited on restrictions and on larger input packets. -/
namespace OwfCommit.V19HonestProofSetup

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

structure Ready (r : X → ℕ) (u : X → Word) (S : ∀ x, CopySetup (H x) (n x))
    (T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)) : Prop where
  engine : Engine r u H
  widths : Widths r u S a b
  cert : ∃ F, Blueprint r u F ∧ ∀ x, Canonical (F x) (T x)

theorem Ready.adapt (D : Ready r u S T) {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun y => r (p y)) v (fun y => u (p y))) :
    Ready (fun y => r (p y)) v (fun y => S (p y)) (fun y => T (p y)) := by
  obtain ⟨F,B,C⟩ := D.cert
  exact ⟨V19HonestProofExecute.adapt D.engine p U,rebase D.widths p U,
    fun y => F (p y),V19HonestProofGuard.rebase B p U,fun y => C (p y)⟩

theorem Ready.sub (D : Ready r u S T) {Y : Type} (p : Y → X) :
    Ready (fun y => r (p y)) (fun y => u (p y)) (fun y => S (p y)) (fun y => T (p y)) :=
  D.adapt p (identity _ _)

theorem Ready.ops (D : Ready r u S T) (input : Fits r u) : Ops r u H :=
  provided input D.engine

variable {e : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily e}

local notation "A" => V19Grid.schedule I.wire f

theorem scheduled
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend e) f)
    (C : Code I) (W : WidthCode e) (input : Fits r u) (N : Computes r u (digits n))
    (normal : ∀ x, V19Parameters.output (n x) 0 < n x)
    {i : ∀ x, Fin ((A).componentsPred (n x)+1)}
    (j : ∀ x, Fin ((A).repetitionsPred (n x)+1)) (J : Computes r u (digits fun x => (i x).val)) :
    Ready r u (fun x => (A).setup (n x)) (fun x => (A).tree (n x) (i x) (j x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have R := plus input cal.root (number input 1)
  have P : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1) :=
    numEq R (fun x => congrArg Nat.succ (V19Grid.inputPred_eq I.wire f (n x)))
  obtain ⟨key,_,out⟩ := V19HashProofEval.widths C input N
  have D := V19RoutineProofWidth.invoke W input N
  have B := V19HonestProofBlueprint.build I.wire f (i := i) input N D P normal J
  refine ⟨V19HonestProofExecute.install hf C W N,⟨R,?_,?_,?_,cal.first,cal.second⟩,
    _,B,fun x => V19HonestProofCodec.scheduled I.wire f (n x) (normal x) (i x) (j x)⟩
  · exact numEq key (fun x => (V19Grid.keyWidth I.wire f (n x)).symm)
  · exact numEq out (fun x => (V19Grid.outputWidth I.wire f (n x)).symm)
  · exact numEq (plus input cal.root (number input 2)) (fun x =>
      (V19Grid.seedWidth I.wire f (n x)).symm)

end OwfCommit.V19HonestProofSetup
