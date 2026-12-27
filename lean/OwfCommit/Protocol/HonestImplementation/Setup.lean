import OwfCommit.Protocol.HonestImplementation.Blueprint

/-! The exact validator resources for an arbitrary component, inherited on restrictions and on larger input packets. -/
namespace OwfCommit.HonestImplementationSetup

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
  exact ⟨HonestImplementationExecute.adapt D.engine p U,rebase D.widths p U,
    fun y => F (p y),HonestImplementationGuard.rebase B p U,fun y => C (p y)⟩

theorem Ready.sub (D : Ready r u S T) {Y : Type} (p : Y → X) :
    Ready (fun y => r (p y)) (fun y => u (p y)) (fun y => S (p y)) (fun y => T (p y)) :=
  D.adapt p (identity _ _)

theorem Ready.ops (D : Ready r u S T) (input : Fits r u) : Ops r u H :=
  provided input D.engine

variable {e : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily e}

local notation "A" => ProtocolGrid.schedule I.wire f

theorem scheduled
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend e) f)
    (C : Code I) (W : WidthCode e) (input : Fits r u) (N : Computes r u (digits n))
    (normal : ∀ x, ThresholdParameters.output (n x) 0 < n x)
    {i : ∀ x, Fin ((A).componentsPred (n x)+1)}
    (j : ∀ x, Fin ((A).repetitionsPred (n x)+1)) (J : Computes r u (digits fun x => (i x).val)) :
    Ready r u (fun x => (A).setup (n x)) (fun x => (A).tree (n x) (i x) (j x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have R := plus input cal.root (number input 1)
  have P : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1) :=
    numEq R (fun x => congrArg Nat.succ (ProtocolGrid.inputPred_eq I.wire f (n x)))
  obtain ⟨key,_,out⟩ := IndexedHashCircuitEval.widths C input N
  have D := WordAlgorithmWidth.invoke W input N
  have B := HonestImplementationBlueprint.build I.wire f (i := i) input N D P normal J
  refine ⟨HonestImplementationExecute.install hf C W N,⟨R,?_,?_,?_,cal.first,cal.second⟩,
    _,B,fun x => HonestImplementationCodec.scheduled I.wire f (n x) (normal x) (i x) (j x)⟩
  · exact numEq key (fun x => (ProtocolGrid.keyWidth I.wire f (n x)).symm)
  · exact numEq out (fun x => (ProtocolGrid.outputWidth I.wire f (n x)).symm)
  · exact numEq (plus input cal.root (number input 2)) (fun x =>
      (ProtocolGrid.seedWidth I.wire f (n x)).symm)

end OwfCommit.HonestImplementationSetup
