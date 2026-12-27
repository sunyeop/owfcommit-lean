import OwfCommit.Circuits.RowSynthesis.Plan
import OwfCommit.Extraction.BranchCircuits.Query
import OwfCommit.Circuits.MeasuredPrograms.ExtendCode

/-! The emitted row, measured selector, and honest suffix share a
single native sender register and a fixed slot bound. -/
namespace OwfCommit.BranchCircuitNative

open ClassicalInteraction
open MeasuredProgramPlan (Plan Bounded)
open RecorderConstructionBranch (Body)
open RecorderConstructionNode (Row History)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width memory observer)
open HonestSuffixCode (Point point payload)
open BranchCircuitData (Rows Reached)
open RowSynthesisCoin (Coin)
open RowSynthesisNative (Inputs Accuracy)
open PivotCircuitView (Fields)
open RowSynthesisPlan (plan bill)
open HonestSuffixCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

def fields (n off pos c : ℕ) (q : Point) : Fields := ⟨n,off,pos,c,q.1,q.2⟩

def charge (A : Program) (n span : ℕ) := 4*span+16+(observer A).fuel n

def limit (A : Program) (n m w z : ℕ) := z + m*charge A n (w+m)

def ticks (m cut : ℕ) := 1 + cut*1 + (m-cut)*3

def body (n k off : ℕ) (coin : Coin) (b : ℕ) : Body Point (memory A n) k :=
  fun pos c q use y => plan hf C W P A (fields n off pos c q) coin b use y k

def query (n k off : ℕ) (coin : Coin) (b m w : ℕ) (cut : Fin (m+1)) (q : Point)
    (y : Bits (w+m)) : Plan (Option (History Point m w)) (memory A n) k :=
  BranchCircuitQuery.ask cut (draw (width A n) k (Nat.clog 2 (cut.val+1)))
    (body hf C W P A n k off coin b) 1
    (HonestSuffix.honest A n k ((ExchangeGrammar.rule I.wire f).valid n) off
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
  have E := RowSynthesisPlan.growth hf C W P A (fields n off pos c q) coin b use y k h x e
  simpa only [fields,charge,show pos+1+c=span by omega] using E

end
end OwfCommit.BranchCircuitNative
