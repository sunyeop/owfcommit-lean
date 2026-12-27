import OwfCommit.Protocol.HonestImplementation.Envelope

/-! Header computation and access to recovered fields under a successful read. -/
namespace OwfCommit.HonestImplementationHeaders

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n a b s d : X → ℕ} {u v w : X → Word} {t : X → Transcript}
    {H : X → Primitives} {S : ∀ x, CopySetup (H x) (n x)}
    {T : ∀ x, TreeCode (H x) (n x) (a x) (b x) (s x) (d x)}
    {h : ∀ x, Header (n x) (S x).keyWidth}

structure Widths (r : X → ℕ) (u : X → Word) (S : ∀ x, CopySetup (H x) (n x)) (a b : X → ℕ) : Prop where
  root : Computes r u (digits fun x => n x+1)
  key : Computes r u (digits fun x => (S x).keyWidth)
  out : Computes r u (digits fun x => (S x).outputWidth)
  seed : Computes r u (digits fun x => (S x).seedWidth)
  first : Computes r u (digits a)
  second : Computes r u (digits b)

structure Fields (r : X → ℕ) (u : X → Word) {k : X → ℕ}
    (h : ∀ x, Header (n x) (k x)) : Prop where
  mask : Computes r u (fun x => List.ofFn (h x).mask)
  key : Computes r u (fun x => List.ofFn (h x).key)
  hash : Computes r u (fun x => (h x).hash)
  phase : Bit r u (fun x => (h x).second)

theorem rebase (D : Widths r u S a b) {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun y => r (p y)) v (fun y => u (p y))) :
    Widths (fun y => r (p y)) v (fun y => S (p y)) (fun y => a (p y)) (fun y => b (p y)) :=
  ⟨U.seq (D.root.restrict p),U.seq (D.key.restrict p),U.seq (D.out.restrict p),
    U.seq (D.seed.restrict p),U.seq (D.first.restrict p),U.seq (D.second.restrict p)⟩

theorem sub (D : Widths r u S a b) {Y : Type} (p : Y → X) :
    Widths (fun y => r (p y)) (fun y => u (p y)) (fun y => S (p y))
      (fun y => a (p y)) (fun y => b (p y)) :=
  rebase D p (identity _ _)

theorem restrict {k : X → ℕ} {h : ∀ x, Header (n x) (k x)} (F : Fields r u h)
    {Y : Type} (p : Y → X) :
    Fields (fun y => r (p y)) (fun y => u (p y)) (fun y => h (p y)) :=
  ⟨F.mask.restrict p,F.key.restrict p,F.hash.restrict p,F.phase.restrict p⟩

theorem front (input : Fits r u) (D : Widths r u S a b) (U : History r u t) :
    Bit r u (fun x => frontOk (S x) (t x)) := by
  obtain ⟨P,K⟩ := HonestImplementationPeek.read input U (number input 0)
  exact both input (both input (natLt input (number input 0) (sizeOfTrace input U))
    (natEq input (len input P) D.root)) (natEq input (len input K) D.key)

theorem key (input : Fits r u) (D : Widths r u S a b) (U : History r u t) :
    Some r u (fun x => (S x).maskKey (r₁ := a x) (t x)) :=
  (front input D (tailPart input U D.first)).output fun _ =>
    congrArg (fun b => [b]) (key_flag ..).symm

theorem parse (input : Fits r u) (D : Widths r u S a b) (U : History r u t) :
    Some r u (fun x => (S x).parseHeader (r₁ := a x) (t x)) := by
  have V := tailPart input U D.first
  have one := number input 1
  obtain ⟨Y,B⟩ := HonestImplementationPeek.read input V one
  have P := both input (front input D V) (natLt input one (sizeOfTrace input V))
  have ok := both input (both input P (natEq input (len input Y) D.out)) (natEq input (len input B) one)
  exact ok.output fun _ => congrArg (fun b => [b]) (header_flag ..).symm

theorem key_data (input : Fits r u) (D : Widths r u S a b) (U : History r u t)
    {k : ∀ x, Bits (n x+1) × Bits (S x).keyWidth}
    (h : ∀ x, (S x).maskKey (r₁ := a x) (t x) = some (k x)) :
    Computes r u (fun x => List.ofFn (k x).2) :=
  (HonestImplementationPeek.read input (tailPart input U D.first) (number input 0)).2.output fun x =>
    (key_read _ _ (h x)).2

theorem unpack (input : Fits r u) (D : Widths r u S a b) (U : History r u t)
    (ok : ∀ x, (S x).parseHeader (r₁ := a x) (t x) = some (h x)) :
    Fields r u h := by
  have V := tailPart input U D.first
  obtain ⟨M,K⟩ := HonestImplementationPeek.read input V (number input 0)
  obtain ⟨Y,B⟩ := HonestImplementationPeek.read input V (number input 1)
  have e := fun x => header_read _ _ (ok x)
  exact ⟨M.output (fun x => (e x).1),K.output (fun x => (e x).2.1),Y.output (fun x => (e x).2.2.1),
    (HonestImplementationPeek.at_head input B).output (fun x => congrArg (fun b => [b]) (e x).2.2.2)⟩

end OwfCommit.HonestImplementationHeaders
