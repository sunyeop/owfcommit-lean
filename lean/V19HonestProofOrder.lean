import V19HonestProofTraverse

/-! Translate anonymous node programs to the two chronological job orders. -/
namespace OwfCommit.V19HonestProofOrder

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
open V19HonestProofTraverse (Traversal Emit)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def emit (g : NodeSpec → Word) (J : Jobs) := J.flatMap fun j => g j.2

def sources (g : NodeSpec → Word) : Event := fun leaf _ p _ => if leaf then g p else []
def parents (g : NodeSpec → Word) : Event := fun leaf _ p _ => if leaf then [] else g p
def second (g : NodeSpec → Word) : Event := fun _ _ _ q => g q

theorem source_eq (g : NodeSpec → Word) (S : Shape) :
    sweep true (sources g) S = emit g (firstSources S) := by
  induction S with
  | source => simp [sweep,sources,emit,firstSources]
  | parent j p q a ch ih =>
    simp [sweep,ih,surround,sources,firstSources,emit]
    exact (V19RoutineProofGather.via (fun i => firstSources (ch i)) (fun z => g z.2)).symm

theorem parent_eq (g : NodeSpec → Word) (S : Shape) :
    sweep true (parents g) S = emit g (firstParents S) := by
  induction S with
  | source => simp [sweep,parents,emit,firstParents]
  | parent j p q a ch ih =>
    simp [sweep,ih,surround,parents,firstParents,emit]
    exact (V19RoutineProofGather.via (fun i => firstParents (ch i)) (fun z => g z.2)).symm

theorem second_eq (g : NodeSpec → Word) (S : Shape) :
    sweep true (second g) S = emit g (secondOrder S) := by
  induction S with
  | source => simp [sweep,second,emit,secondOrder]
  | parent j p q a ch ih =>
    simp [sweep,ih,surround,second,secondOrder,emit]
    exact (V19RoutineProofGather.via (fun i => secondOrder (ch i)) (fun z => g z.2)).symm

variable {X : Type} {r : X → ℕ} {u : X → Word} {S : X → Shape} {g : X → NodeSpec → Word}

def Supply (r : X → ℕ) (u : X → Word) (g : X → NodeSpec → Word) :=
  ∀ {Y : Type} (p : Y → X) {v : Y → Word} {P : Y → NodeSpec},
    Fits (fun i => r (p i)) v → Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Spec (fun i => r (p i)) v P →
    Computes (fun i => r (p i)) v (fun i => g (p i) (P i))

theorem first (input : Fits r u) (D : Traversal r u S) (G : Supply r u g) :
    Computes r u (fun x => emit (g x) (firstSources (S x) ++ firstParents (S x))) := by
  have L : Emit r u (fun x => sources (g x)) := by
    intro Y p v a P Q h U _ A _ leaf
    cases leaf
    · exact literal h []
    · exact G p h U A
  have R : Emit r u (fun x => parents (g x)) := by
    intro Y p v a P Q h U _ A _ leaf
    cases leaf
    · exact G p h U A
    · exact literal h []
  apply (cat input (D.run (e := fun x => sources (g x)) input L true) (D.run (e := fun x => parents (g x)) input R true)).output
  intro x
  rw [source_eq,parent_eq]
  exact List.flatMap_append.symm

theorem later (input : Fits r u) (D : Traversal r u S) (G : Supply r u g) :
    Computes r u (fun x => emit (g x) (secondOrder (S x))) := by
  have Z : Emit r u (fun x => second (g x)) := by
    intro Y p v a P Q h U _ _ B leaf
    exact G p h U B
  exact (D.run (e := fun x => second (g x)) input Z true).output (fun _ => second_eq ..)

end OwfCommit.V19HonestProofOrder
