import V19HonestProofDigits
import V19HonestProofGuard

/-! Compute the exact three widths of each selected node in either phase. -/
namespace OwfCommit.V19HonestProofSpec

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

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : V19Grid.KeyWire F) (f : FunctionFamily d)

abbrev row (K : V19Grid.KeyWire F) (f : FunctionFamily d) (n : ℕ) :=
  Fin ((V19Grid.schedule K f).componentsPred n+1)

theorem level_hash {n : ℕ} (h : output n 0 < n) (i : row K f n)
    (j : ℕ) (hj : j ≤ depth n) (b : Bool) :
    let A := V19Grid.rootPred F n+1
    let t := base n A i.val+1
    let k := mid n A i.val (j-1)
    (pick b (widths (d n) (V19Grid.thresholdAt K f n h i) h j)).hashWidth =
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
    (A : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1))
    (h : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val))
    (J : Computes r u (digits j)) (ok : ∀ x, j x ≤ depth (n x)) (b : Bool) :
    Spec r u (fun x => pick b (widths (d (n x)) (V19Grid.thresholdAt K f (n x) (h x) (i x)) (h x) (j x))) := by
  have one := number input 1
  have prev := minus input J one
  have W := out input N prev
  have leaf := testLt input J one (maximum input N D) (times input (number input 7) W)
  refine ⟨numEq leaf (fun _ => (level_input ..).symm),numEq (out input N J)
    (fun _ => (level_output ..).symm),?_⟩
  have t := plus input (source_code input N A I) one
  have threshold := plus input (times input (number input 2) (logTwo input N)) (number input 4)
  have L : Computes r u (digits fun x => sourceWidth (n x)
      (base (n x) (V19Grid.rootPred F (n x)+1) (i x).val+1) b) := by
    cases b
    · exact minus input t threshold
    · exact minus input (minus input N t) threshold
  have m := mid_code input N A I prev (fun x => (Nat.sub_le _ _).trans (ok x))
  have G : Computes r u (digits fun x =>
      let k := mid (n x) (V19Grid.rootPred F (n x)+1) (i x).val (j x-1)
      if b then 7-k else k+1) := by
    cases b
    · exact plus input m one
    · exact minus input (number input 7) m
  have R := minus input (times input G (minus input W one)) (number input 3)
  exact numEq (testLt input J one L R) (fun x => (level_hash K f (h x) (i x) (j x) (ok x) b).symm)

theorem atRoot (input : Fits r u) (N : Computes r u (digits n))
    (A : Computes r u (digits fun x => V19Grid.rootPred F (n x)+1))
    (h : ∀ x, output (n x) 0 < n x) {i : ∀ x, row K f (n x)}
    (I : Computes r u (digits fun x => (i x).val)) (b : Bool) :
    Spec r u (fun x => rootSpec (n x) (V19Grid.rootPred F (n x)+1)
      (V19Grid.thresholdAt K f (n x) (h x) (i x)).2.2 (Nat.zero_lt_succ _) b) := by
  let β := fun x => (V19Grid.thresholdAt K f (n x) (h x) (i x)).2.2.val
  have B : Computes r u (digits β) := numEq (root_code input A I)
    (fun x => (root_value K f (h x) (i x)).symm)
  have t : Computes r u (digits fun x => if b then V19Grid.rootPred F (n x)+1-β x else β x) := by
    cases b
    · exact B
    · exact minus input A B
  have k := calcK input N
  have c := number input 42
  exact ⟨times input A k,A,V19RoutineProofSum.floor input
    (times input (plus input (times input c t) A) k) c⟩

end OwfCommit.V19HonestProofSpec
