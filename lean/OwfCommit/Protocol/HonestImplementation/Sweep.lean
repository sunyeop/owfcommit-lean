import OwfCommit.Protocol.HonestImplementation.Blueprint
import OwfCommit.Protocol.HonestImplementation.Cases
import OwfCommit.Trees.ExchangeGrammar
import OwfCommit.Machines.WordAlgorithms.Sequence
import OwfCommit.Machines.WordAlgorithms.Gather

/-! Generate either traversal of a regular tree. Each node emits a variable length word depending on its two public specifications, its role and its arity. -/
namespace OwfCommit.HonestImplementationSweep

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Event := Bool → ℕ → NodeSpec → NodeSpec → Word

def surround (post : Bool) (self rest : Word) : Word :=
  if post then rest ++ self else self ++ rest

def sweep (post : Bool) (e : Event) : Shape → Word
  | .source _ p q => e true 0 p q
  | .parent _ p q a ch =>
    surround post (e false a p q) (gather fun i => sweep post e (ch i))

def level (W : ℕ → NodeSpec × NodeSpec) (post : Bool) (e : Event) : ℕ → Word
  | 0 => e true 0 (W 0).1 (W 0).2
  | j+1 => surround post (e false 7 (W (j+1)).1 (W (j+1)).2)
    (copies 7 (level W post e j))

theorem regular (W : ℕ → NodeSpec × NodeSpec) (post : Bool) (e : Event) (j s : ℕ) :
    sweep post e (Shape.regular W j s) = level W post e j := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [Shape.regular,sweep,level,ih,copies]

theorem top (W : ℕ → NodeSpec × NodeSpec) (post : Bool) (e : Event)
    (m h : ℕ) (R : NodeSpec × NodeSpec) :
    sweep post e (Shape.thresholdTree m h R W) =
      surround post (e false m R.1 R.2) (copies m (level W post e h)) := by
  simp only [Shape.thresholdTree,sweep,regular,copies]

theorem surround_len (post : Bool) (a b : Word) :
    (surround post a b).length = a.length+b.length := by
  cases post <;> simp [surround,Nat.add_comm]

theorem level_len (W : ℕ → NodeSpec × NodeSpec) (post : Bool) (e : Event) (h c : ℕ)
    (base : (e true 0 (W 0).1 (W 0).2).length ≤ c)
    (bound : ∀ i : Fin (h+1), (e false 7 (W i.val).1 (W i.val).2).length ≤ c)
    (j : ℕ) (ok : j ≤ h) :
    (level W post e j).length + c ≤ 7^j * (2*c) := by
  induction j with
  | zero => rw [level,pow_zero,one_mul]; omega
  | succ j ih =>
    have t : (e false 7 (W (j+1)).1 (W (j+1)).2).length ≤ c :=
      bound ⟨j+1,by omega⟩
    have z := ih (by omega)
    rw [level,surround_len,copies_len,pow_succ',Nat.mul_assoc]
    omega

variable {X : Type} {r h : X → ℕ} {u v w : X → Word} {W : X → ℕ → NodeSpec × NodeSpec}
    {e : X → Event}

theorem attach (input : Fits r u) (post : Bool) (A : Computes r u v) (B : Computes r u w) :
    Computes r u (fun x => surround post (v x) (w x)) := by
  cases post
  · exact cat input A B
  · exact cat input B A

def Available (r : X → ℕ) (u : X → Word) (h : X → ℕ)
    (W : X → ℕ → NodeSpec × NodeSpec) (e : X → Event) :=
  ∀ {Y : Type} (p : Y → X) {v : Y → Word} {j : Y → ℕ}, Fits (fun i => r (p i)) v →
    Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Computes (fun i => r (p i)) v (digits j) → (∀ i, j i ≤ h (p i)) →
    Computes (fun i => r (p i)) v (fun i =>
      e (p i) false 7 (W (p i) (j i)).1 (W (p i) (j i)).2)

theorem compute (input : Fits r u) (H : Computes r u (digits h))
    (power : Poly r (fun x => 7^h x)) (post : Bool)
    (base : Computes r u (fun x => e x true 0 (W x 0).1 (W x 0).2))
    (D : Available r u h W e) :
    Computes r u (fun x => level (W x) post (e x) (h x)) := by
  let L := fun x => h x+1
  have count := plus input H (number input 1)
  have space := room input count
  have A := D (fun i : Range L => i.1) space (WordAlgorithmPair.tail space)
    (GateArithmeticTable.index input count) (fun i => Nat.le_of_lt_succ i.2.isLt)
  obtain ⟨c,k,len⟩ := fits_of_computes A space
  let b := fun x => (e x true 0 (W x 0).1 (W x 0).2).length
  have cost : Poly r (fun x => c*(r x+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  have lim := power.mul ((const r 2).mul (cost.add (fits_of_computes base input)))
  let p := fun i : Range h => i.1
  let f := fun x => level (W x) post (e x)
  have bound : Fits (source h r) (WordAlgorithmFold.state h f) := by
    apply (lim.restrict p).mono
    intro i
    have hj := i.2.isLt.le
    have low := level_len (W i.1) post (e i.1) (h i.1) (c*(r i.1+1)^k + b i.1)
      (Nat.le_add_left _ _) (fun j => (len ⟨i.1,j⟩).trans (Nat.le_add_right _ _)) i.2.val hj
    exact (Nat.le_add_right _ _).trans (low.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)))
  apply WordAlgorithmFold.fold (f := f) input H base bound
  intro R orig J prev
  have next := D p R orig (plus R J (number R 1)) (fun i => i.2.isLt)
  exact attach R post next (multiplication R (number R 7) prev)

end OwfCommit.HonestImplementationSweep
