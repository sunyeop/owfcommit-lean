import V19HonestProofSweep
import V19HonestProofSetup

/-! Use the public grid to compute words in the traversal orders used by the two native phases. -/
namespace OwfCommit.V19HonestProofTraverse

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram)
open V19CircuitProofTable (room lift index source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19Parameters V19HonestProofLevels V19HonestProofSeeds
open V19HonestProofMaximum (usage maxSender)
open V19HonestProofCalendar (rowBits exchange coins charge line phase)
open V19HonestProofCompute V19HonestProofGrid
open V19HonestProofMeasure (grid repeats measure exchanges)
open V19PublicKey V19IndexedWireHash
open V19RoutineProofSum (floor)
open NativeHonestTree (NodeSpec Shape)
open V19HonestProofDigits (base mid source_value root_value mid_value source_code root_code mid_code)
open V19HonestProofNode (Node)
open V19HonestProofSpec (pick Spec row)
open V19HonestProofStamp (template)
open V19RoutineProofGather (gather)
open TreeOpeningCodec (unary firstEncode)
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
open V19HonestProofRegular (layer datum makeTop)
open V19HonestProofGuard (Blueprint)
open V19HonestProofCodec (Canonical)
open V19HonestProofRegular (copies copies_len multiplication)
open V19HonestProofBlueprint (selected)
open V19HonestProofCases (Some Bit byTest defaultCase bindFlag flag yes no)
open V19RoutineProofPredicate
open V19RoutineProofGather (same)
open V19RoutineProofSequence (Data chunk serial total)
open NativeTape.Reader (Jobs firstSources firstParents secondOrder)
open V19Abort (ExchangeRule ExchangeRules rowRules phaseRules copyFormat CopyFormat atExchange)
open TwoPhaseCommitment InteractiveHashing HonestOpening
open V19HonestProofSweep (Event sweep surround attach level Available)
open V19HonestProofPrograms (Calendar)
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

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)

theorem selected_word (input : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) (E : Emit r u e) (post : Bool) :
    Computes r u (fun x => sweep post (e x) (selected K f (ok x) (i x))) := by
  let W := fun x => widths (d (n x)) (V19Grid.thresholdAt K f (n x) (ok x) (i x)) (ok x)
  have Av : Available r u (fun x => depth (n x)) W e := by
    intro Y p v j h U J hj
    have S := V19HonestProofSpec.atLevel K f (n := fun y => n (p y)) (i := fun y => i (p y))
      h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
      (fun y => ok (p y)) (U.seq (I.restrict p)) J hj
    exact E p h U (number h 7) (S false) (S true) false
  have L := V19HonestProofSpec.atLevel K f (i := i) input N D A ok I (number input 0)
    (fun _ => Nat.zero_le _)
  have B := E id input (identity _ _) (number input 0) (L false) (L true) true
  have child := V19HonestProofSweep.compute input (logTwo input N) (bound7 input N) post B Av
  have R := V19HonestProofSpec.atRoot K f (i := i) input N A ok I
  have root := E id input (identity _ _) A (R false) (R true) false
  apply (attach input post root (multiplication input A child)).output
  intro x
  dsimp only [V19HonestProofBlueprint.selected,V19Parameters.tree]
  rw [V19HonestProofSweep.top]
  rfl

theorem build (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) :
    Traversal r u (fun x => selected K f (ok x) (i x)) := by
  constructor
  intro Y p v g h U E post
  exact selected_word K f (n := fun y => n (p y)) (i := fun y => i (p y))
    h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
    (fun y => ok (p y)) (U.seq (I.restrict p)) E post

variable {I : Index F} {f : FunctionFamily d}
local notation "A" => V19Grid.schedule I.wire f

theorem scheduled (C : Code I) (W : WidthCode d) (input : Fits r u) (N : Computes r u (digits n))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row I.wire f (n x)}
    (J : Computes r u (digits fun x => (i x).val)) :
    Traversal r u (fun x => V19Abort.shapeAt I.wire f (n x) (ok x) (i x)) := by
  have cal := V19HonestProofPrograms.build f C W input N
  have R := plus input cal.root (number input 1)
  have P : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1) :=
    numEq R (fun x => congrArg Nat.succ (V19Grid.inputPred_eq I.wire f (n x)))
  exact build I.wire f (i := i) N (V19RoutineProofWidth.invoke W input N) P ok J

end OwfCommit.V19HonestProofTraverse
