import V19EmitProofPlan
import V19BranchProofQuery
import V19FlowProofExtendCode

/-! The emitted row, measured selector, and honest suffix share a
single native sender register and a fixed slot bound. -/
namespace OwfCommit.V19BranchProofNative

open ClassicalInteraction
open V19FlowProofPlan (Plan Bounded)
open V19CampaignProofBranch (Body)
open V19CampaignProofNode (Row History)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width memory observer)
open V19TailProofCode (Point point payload)
open V19BranchProofData (Rows Reached)
open V19EmitProofCoin (Coin)
open V19EmitProofNative (Inputs Accuracy)
open V19PivotProofView (Fields)
open V19EmitProofPlan (plan bill)
open V19TailProofCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

def fields (n off pos c : ℕ) (q : Point) : Fields := ⟨n,off,pos,c,q.1,q.2⟩

def charge (A : Program) (n span : ℕ) := 4*span+16+(observer A).fuel n

def limit (A : Program) (n m w z : ℕ) := z + m*charge A n (w+m)

def ticks (m cut : ℕ) := 1 + cut*1 + (m-cut)*3

def body (n k off : ℕ) (coin : Coin) (b : ℕ) : Body Point (memory A n) k :=
  fun pos c q use y => plan hf C W P A (fields n off pos c q) coin b use y k

def query (n k off : ℕ) (coin : Coin) (b m w : ℕ) (cut : Fin (m+1)) (q : Point)
    (y : Bits (w+m)) : Plan (Option (History Point m w)) (memory A n) k :=
  V19BranchProofQuery.ask cut (draw (width A n) k (Nat.clog 2 (cut.val+1)))
    (body hf C W P A n k off coin b) 1
    (V19TailProof.honest A n k ((V19Abort.rule I.wire f).valid n) off
      (m-cut.val) w cut.val) q y


structure Enough (n k off : ℕ) (coin : Coin) (b m w z : ℕ) : Prop where
  fuel : A.gates.fuel n ≤ k
  span : w+m ≤ k
  row : ∀ pos c, pos+c+1 = w+m → ∀ q, (point q).length ≤ limit A n m w z →
    ∀ use y, bill hf C W P A (fields n off pos c q) coin b use y ≤ k

variable {n k off b m w z : ℕ} {coin : Coin}

theorem Enough.bits (E : Enough hf C W P A n k off coin b m w z) (cut : Fin (m+1)) :
    Nat.clog 2 (cut.val+1) ≤ k :=
  (Nat.clog_le_of_le_pow (Nat.lt_pow_self Nat.one_lt_two) :
    Nat.clog 2 (cut.val+1) ≤ cut.val).trans (by have := E.span; omega)

theorem Enough.tail (E : Enough hf C W P A n k off coin b m w z) (cut : Fin (m+1)) :
    w+(m-cut.val) ≤ k := (Nat.add_le_add_left (Nat.sub_le _ _) _).trans E.span

theorem room (A : Program) (n m w z : ℕ) (cut : Fin (m+1)) (q : Point) (h : (point q).length ≤ z) :
    (point q).length + cut.val * charge A n (w+m) ≤ limit A n m w z :=
  Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ cut.isLt))

theorem span {m w cut pos c : ℕ} (le : cut ≤ m)
    (h : Reached cut (w+(m-cut)) 0 pos c) : pos+c+1 = w+m := by
  unfold Reached at h
  omega

theorem growth (n k off : ℕ) (coin : Coin) (b span pos c : ℕ) (eq : pos+c+1 = span)
    (q : Point) (use : Bool) (y : Bits (c+1)) (h : List (Bits k)) (x : Row Point c)
    (e : (body hf C W P A n k off coin b pos c q use y).output h = some x) :
    (point x.2.2.1).length ≤ (point q).length + charge A n span := by
  have E := V19EmitProofPlan.growth hf C W P A (fields n off pos c q) coin b use y k h x e
  simpa only [fields,charge,show pos+1+c=span by omega] using E

end
end OwfCommit.V19BranchProofNative
