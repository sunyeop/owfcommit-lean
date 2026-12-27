import OwfCommit.Protocol.HonestImplementation.Regular

/-! Uniform construction of both public shape descriptions for any scheduled component. -/
namespace OwfCommit.HonestImplementationBlueprint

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r h : X → ℕ} {u : X → Word} {W : X → ℕ → NodeSpec × NodeSpec}

def Available (r : X → ℕ) (u : X → Word) (h : X → ℕ) (W : X → ℕ → NodeSpec × NodeSpec)
    (b : Bool) :=
  ∀ {Y : Type} (p : Y → X) {v : Y → Word} {j : Y → ℕ}, Fits (fun i => r (p i)) v →
    Computes (fun i => r (p i)) v (fun i => u (p i)) →
    Computes (fun i => r (p i)) v (digits j) → (∀ i, j i ≤ h (p i)) →
    Computes (fun i => r (p i)) v (fun i => datum (pick b (W (p i) (j i))))

theorem regular (input : Fits r u) (H : Computes r u (digits h))
    (power : Poly r (fun x => 7^h x)) (b : Bool) (D : Available r u h W b) :
    Computes r u (fun x => layer (W x) b (h x)) := by
  let L := fun x => h x+1
  have count := plus input H (number input 1)
  have space := room input count
  have A := D (fun i : Range L => i.1) space (WordAlgorithmPair.tail space)
    (GateArithmeticTable.index input count) (fun i => Nat.le_of_lt_succ i.2.isLt)
  obtain ⟨c,k,len⟩ := fits_of_computes A space
  have cost : Poly r (fun x => c*(r x+1)^k) := ⟨c,k,fun _ => le_rfl⟩
  have lim := power.mul ((const r 2).mul (cost.add (const r 10)))
  let p := fun i : Range h => i.1
  let f := fun x => layer (W x) b
  have bound : Fits (source h r) (WordAlgorithmFold.state h f) := by
    apply (lim.restrict p).mono
    intro i
    have hj := i.2.isLt.le
    have low := HonestImplementationRegular.length_le (W i.1) b (h i.1) (c*(r i.1+1)^k)
      (fun j => len ⟨i.1,j⟩) i.2.val hj
    exact (Nat.le_add_right _ _).trans (low.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)))
  have start := D id input (identity _ u) (number input 0) (fun _ => Nat.zero_le _)
  apply WordAlgorithmFold.fold (f := f) input H
    (cat input (literal input [false]) (cat input start (literal input (GraphWire.frame [])))) bound
  intro R orig J prev
  have next := D p R orig (plus R J (number R 1)) (fun i => i.2.isLt)
  exact HonestImplementationRegular.makeTop R next (number R 7) prev

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
    {n : X → ℕ}

noncomputable def selected {m : ℕ} (normal : output m 0 < m) (i : row K f m) :=
  ThresholdParameters.tree (d m) (ProtocolGrid.thresholdAt K f m normal i) normal (Nat.zero_lt_succ _)

theorem build (input : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1))
    (ok : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) :
    Blueprint r u (fun x => selected K f (ok x) (i x)) := by
  intro b
  let W := fun x => widths (d (n x)) (ProtocolGrid.thresholdAt K f (n x) (ok x) (i x)) (ok x)
  have Av : Available r u (fun x => depth (n x)) W b := by
    intro Y p v j h U J hj
    exact HonestImplementationRegular.code h (HonestImplementationSpec.atLevel K f
      (n := fun y => n (p y)) (i := fun y => i (p y))
      h (U.seq (N.restrict p)) (U.seq (D.restrict p)) (U.seq (A.restrict p))
      (fun y => ok (p y)) (U.seq (I.restrict p)) J hj b)
  have child := regular input (logTwo input N) (bound7 input N) b Av
  have root := HonestImplementationRegular.code input (HonestImplementationSpec.atRoot K f (i := i) input N A ok I b)
  apply (makeTop input root A child).output
  intro x
  dsimp only [selected,ThresholdParameters.tree]
  rw [HonestImplementationRegular.root]
  cases b <;> rfl

end OwfCommit.HonestImplementationBlueprint
