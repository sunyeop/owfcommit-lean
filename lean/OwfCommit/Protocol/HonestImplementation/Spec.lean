import OwfCommit.Protocol.HonestImplementation.Digits
import OwfCommit.Protocol.HonestImplementation.Guard

/-! Compute the exact three widths of each selected node in either phase. -/
namespace OwfCommit.HonestImplementationSpec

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def pick (b : Bool) (v : NodeSpec × NodeSpec) := if b then v.2 else v.1

structure Spec {X : Type} (r : X → ℕ) (u : X → Word) (M : X → NodeSpec) : Prop where
  input : Computes r u (digits fun x => (M x).inputWidth)
  output : Computes r u (digits fun x => (M x).outputWidth)
  hash : Computes r u (digits fun x => (M x).hashWidth)

theorem level_input {n N : ℕ} (d : ℕ) (θ : Grid n N) (h : output n 0 < n) (j : ℕ) (b : Bool) :
    (pick b (widths d θ h j)).inputWidth =
      if j < 1 then max n d else 7*output n (j-1) := by
  cases j <;> cases b <;> rfl

theorem level_output {n N : ℕ} (d : ℕ) (θ : Grid n N) (h : output n 0 < n) (j : ℕ) (b : Bool) :
    (pick b (widths d θ h j)).outputWidth = output n j := by
  cases j <;> cases b <;> rfl

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

abbrev row (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d) (n : ℕ) :=
  Fin ((ProtocolGrid.schedule K f).componentsPred n+1)

theorem level_hash {n : ℕ} (h : output n 0 < n) (i : row K f n)
    (j : ℕ) (hj : j ≤ depth n) (b : Bool) :
    let A := ProtocolGrid.rootPred F n+1
    let t := base n A i.val+1
    let k := mid n A i.val (j-1)
    (pick b (widths (d n) (ProtocolGrid.thresholdAt K f n h i) h j)).hashWidth =
      if j < 1 then sourceWidth n t b
      else (if b then 7-k else k+1)*(output n (j-1)-1)-3 := by
  dsimp only
  cases j with
  | zero =>
    rw [← source_value K f h i]
    cases b <;> rfl
  | succ j =>
    have ok : j < depth n := hj
    simp only [Nat.add_sub_cancel,Nat.not_lt_zero,Nat.succ_lt_succ_iff,ite_false]
    rw [← mid_value K f h i ⟨j,ok⟩]
    cases b <;> simp [pick,widths,ok,internal,branchWidth]

variable {X : Type} {r n j : X → ℕ} {u : X → Word}

theorem atLevel (input : Fits r u) (N : Computes r u (digits n))
    (D : Computes r u (digits fun x => d (n x)))
    (A : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1))
    (h : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val))
    (J : Computes r u (digits j)) (ok : ∀ x, j x ≤ depth (n x)) (b : Bool) :
    Spec r u (fun x => pick b (widths (d (n x)) (ProtocolGrid.thresholdAt K f (n x) (h x) (i x)) (h x) (j x))) := by
  have one := number input 1
  have prev := minus input J one
  have W := out input N prev
  have leaf := testLt input J one (maximum input N D) (times input (number input 7) W)
  refine ⟨numEq leaf (fun _ => (level_input ..).symm),numEq (out input N J)
    (fun _ => (level_output ..).symm),?_⟩
  have t := plus input (source_code input N A I) one
  have threshold := plus input (times input (number input 2) (logTwo input N)) (number input 4)
  have L : Computes r u (digits fun x => sourceWidth (n x)
      (base (n x) (ProtocolGrid.rootPred F (n x)+1) (i x).val+1) b) := by
    cases b
    · exact minus input t threshold
    · exact minus input (minus input N t) threshold
  have m := mid_code input N A I prev (fun x => (Nat.sub_le _ _).trans (ok x))
  have G : Computes r u (digits fun x =>
      let k := mid (n x) (ProtocolGrid.rootPred F (n x)+1) (i x).val (j x-1)
      if b then 7-k else k+1) := by
    cases b
    · exact plus input m one
    · exact minus input (number input 7) m
  have R := minus input (times input G (minus input W one)) (number input 3)
  exact numEq (testLt input J one L R) (fun x => (level_hash K f (h x) (i x) (j x) (ok x) b).symm)

theorem atRoot (input : Fits r u) (N : Computes r u (digits n))
    (A : Computes r u (digits fun x => ProtocolGrid.rootPred F (n x)+1))
    (h : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) (b : Bool) :
    Spec r u (fun x => rootSpec (n x) (ProtocolGrid.rootPred F (n x)+1)
      (ProtocolGrid.thresholdAt K f (n x) (h x) (i x)).2.2 (Nat.zero_lt_succ _) b) := by
  let β := fun x => (ProtocolGrid.thresholdAt K f (n x) (h x) (i x)).2.2.val
  have B : Computes r u (digits β) := numEq (root_code input A I)
    (fun x => (root_value K f (h x) (i x)).symm)
  have t : Computes r u (digits fun x => if b then ProtocolGrid.rootPred F (n x)+1-β x else β x) := by
    cases b
    · exact B
    · exact minus input A B
  have k := calcK input N
  have c := number input 42
  exact ⟨times input A k,A,WordAlgorithmSum.floor input
    (times input (plus input (times input c t) A) k) c⟩

end OwfCommit.HonestImplementationSpec
