import OwfCommit.Protocol.HonestImplementation.Sweep
import OwfCommit.Protocol.HonestImplementation.Setup

/-! Use the public grid to compute words in the traversal orders used by the two native phases. -/
namespace OwfCommit.HonestImplementationTraverse

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open ThresholdParameters HonestImplementationLevels HonestImplementationSeeds
open HonestImplementationMaximum (usage maxSender)
open HonestImplementationCalendar (rowBits exchange coins charge line phase)
open HonestImplementationCompute HonestImplementationGrid
open HonestImplementationMeasure (grid repeats measure exchanges)
open PublicHashKey IndexedWireHash
open WordAlgorithmSum (floor)
open NativeHonestTree (NodeSpec Shape)
open HonestImplementationDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open HonestImplementationNode (Node)
open HonestImplementationSpec (pick Spec row)
open HonestImplementationStamp (template)
open WordAlgorithmGather (gather)
open TreeOpeningCodec (unary firstEncode)
open GateArithmeticPacket (cat)
open HonestImplementationBits (len)
open HonestImplementationRegular (layer datum makeTop)
open HonestImplementationGuard (Blueprint)
open HonestImplementationCodec (Canonical)
open HonestImplementationRegular (copies copies_len multiplication)
open HonestImplementationBlueprint (selected)
open HonestImplementationCases (Some Bit byTest defaultCase bindFlag flag yes no)
open WordAlgorithmPredicate
open WordAlgorithmGather (same)
open WordAlgorithmSequence (Data chunk serial total)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
open ExchangeGrammar (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open HonestImplementationSweep (Event sweep surround attach level Available)
open HonestImplementationPrograms (Calendar)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {e : X → Event}

def Emit (r : X → ℕ) (u : X → Word) (e : X → Event) :=
  ∀ {Y : Type} (p : Y → X) {v : Y → Word} {a : Y → ℕ} {P Q : Y → NodeSpec},
    Fits (fun i => r (p i)) v → Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Computes (fun i => r (p i)) v (digits a) →
    Spec (fun i => r (p i)) v P → Spec (fun i => r (p i)) v Q →
    ∀ leaf, Computes (fun i => r (p i)) v (fun i => e (p i) leaf (a i) (P i) (Q i))

structure Traversal (r : X → ℕ) (u : X → Word) (S : X → Shape) : Prop where
  walk : ∀ {Y : Type} (p : Y → X) {v : Y → Word} {e : Y → Event},
    Fits (fun i => r (p i)) v → Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Emit (fun i => r (p i)) v e → ∀ post,
      Computes (fun i => r (p i)) v (fun i => sweep post (e i) (S (p i)))

theorem Traversal.sub {S : X → Shape} (D : Traversal r u S)
    {Y : Type} (p : Y → X) {v : Y → Word}
    (U : Computes (fun i => r (p i)) v (fun i => u (p i))) :
    Traversal (fun i => r (p i)) v (fun i => S (p i)) :=
  by
    constructor
    intro Z q w g h V E post
    exact D.walk (p ∘ q) h (V.seq (U.restrict q)) E post

theorem Traversal.run {S : X → Shape} (D : Traversal r u S) (input : Fits r u)
    (E : Emit r u e) (post : Bool) : Computes r u (fun i => sweep post (e i) (S i)) :=
  D.walk id input (identity _ _) E post

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

theorem selected_word (input : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) (E : Emit r u e) (post : Bool) :
    Computes r u (fun x => sweep post (e x) (selected K f (ok x) (i x))) := by
  let W := fun x => widths (d (n x)) (ProtocolGrid.thresholdAt K f (n x) (ok x) (i x)) (ok x)
  have Av : Available r u (fun x => depth (n x)) W e := by
    intro Y p v j h U J hj
    have S := HonestImplementationSpec.atLevel K f (n := fun y => n (p y)) (i := fun y => i (p y))
      h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
      (fun y => ok (p y)) (U.seq (I.restrict p)) J hj
    exact E p h U (number h 7) (S false) (S true) false
  have L := HonestImplementationSpec.atLevel K f (i := i) input N D A ok I (number input 0)
    (fun _ => Nat.zero_le _)
  have B := E id input (identity _ _) (number input 0) (L false) (L true) true
  have child := HonestImplementationSweep.compute input (logTwo input N) (bound7 input N) post B Av
  have R := HonestImplementationSpec.atRoot K f (i := i) input N A ok I
  have root := E id input (identity _ _) A (R false) (R true) false
  apply (attach input post root (multiplication input A child)).output
  intro x
  dsimp only [HonestImplementationBlueprint.selected,ThresholdParameters.tree]
  rw [HonestImplementationSweep.top]
  rfl

theorem build (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) :
    Traversal r u (fun x => selected K f (ok x) (i x)) := by
  constructor
  intro Y p v g h U E post
  exact selected_word K f (n := fun y => n (p y)) (i := fun y => i (p y))
    h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
    (fun y => ok (p y)) (U.seq (I.restrict p)) E post

variable {I : Index F} {f : FunctionFamily d}
local notation "A" => ProtocolGrid.schedule I.wire f

theorem scheduled (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row I.wire f (n x)}
    (J : Computes r u (digits fun x => (i x).val)) :
    Traversal r u (fun x => ExchangeGrammar.shapeAt I.wire f (n x) (ok x) (i x)) := by
  have cal := HonestImplementationPrograms.build f C W input N
  have R := plus input cal.root (number input 1)
  have P : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1) :=
    numEq R (fun x => congrArg Nat.succ (ProtocolGrid.inputPred_eq I.wire f (n x)))
  exact build I.wire f (i := i) N (WordAlgorithmWidth.invoke W input N) P ok J

end OwfCommit.HonestImplementationTraverse
