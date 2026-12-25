import V19BranchProofNative
import V19EmitProofProcedure

/-! A single polynomial slot budget works for all selectors and all
actual messages below a prescribed starting bound. The estimate uses
the largest encoded point along the trajectory. -/
namespace OwfCommit.V19BranchProofBudget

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

open V19BranchProofNative (fields limit charge Enough)
open V19RoutineProofGrowth (self)
open V19EmitProofProcedure (polynomial)

variable {X : Type} {r n m w z off b : X → ℕ} {coin : X → Coin}

structure Request (span z off : X → ℕ) where
  x : X
  offset : ℕ
  pos : ℕ
  c : ℕ
  q : Point
  use : Bool
  y : Bits (c+1)
  he : offset ≤ off x
  hj : pos+c+1 = span x
  hq : (point q).length ≤ z x

theorem capacity (A : Program) (N : Poly r n) (M : Poly r m) (L : Poly r w) (Z : Poly r z) :
    Poly r (fun x => limit A (n x) (m x) (w x) (z x)) :=
  Z.add (M.mul ((((const r 4).mul (L.add M)).add (const r 16)).add (N.fuel (observer A))))

local notation "R" => Request (fun i => w i + m i) (fun i => limit A (n i) (m i) (w i) (z i)) off

theorem bills (N : Poly r n) (M : Poly r m) (L : Poly r w) (Z : Poly r z)
    (O : Poly r off) (D : Poly r (fun i => (coin i).total)) (B : Poly r b) (h : ∀ i, 0 < b i) :
    Poly (fun i : R => r i.x) (fun i => bill hf C W P A
      (fields (n i.x) i.offset i.pos i.c i.q) (coin i.x) (b i.x) i.use i.y) := by
  let a : R → X := Request.x
  let F₀ : R → Fields := fun i => fields (n i.x) i.offset i.pos i.c i.q
  have H := (L.add M).restrict a
  apply polynomial hf C W P A (z := F₀) (c := fun i => coin (a i)) (b := fun i => b (a i))
    (fun i => i.use) (fun i => i.y) (N.restrict a) ((O.restrict a).mono Request.he)
  · exact H.mono fun i => by change i.pos ≤ w i.x + m i.x; have := i.hj; omega
  · exact H.mono fun i => by change i.c ≤ w i.x + m i.x; have := i.hj; omega
  · exact ((capacity A N M L Z).restrict a).mono Request.hq
  · exact D.restrict a
  · exact B.restrict a
  · exact fun i => h (a i)

theorem reserve (N : Poly r n) (M : Poly r m) (L : Poly r w) (Z : Poly r z)
    (O : Poly r off) (D : Poly r (fun i => (coin i).total)) (B : Poly r b) (h : ∀ i, 0 < b i) :
    ∃ c k : ℕ, ∀ i offset slot, offset ≤ off i → c * (r i + 1)^k ≤ slot →
      Enough hf C W P A (n i) slot offset (coin i) (b i) (m i) (w i) (z i) := by
  obtain ⟨d₀,k₀,U⟩ := bills (coin := coin) hf C W P A N M L Z O D B h
  have total := ((N.fuel A.gates).add (L.add M)).add
    ((const r d₀).mul (((self r).add (const r 1)).pow k₀))
  obtain ⟨c,k,T⟩ := total
  refine ⟨c,k,?_⟩
  intro i offset slot ok high
  have le : A.gates.fuel (n i)+(w i+m i)+d₀*(r i+1)^k₀ ≤ slot := (T i).trans high
  refine ⟨by omega,by omega,?_⟩
  intro pos row eq q small use y
  exact (U ⟨i,offset,pos,row,q,use,y,ok,eq,small⟩).trans
    (show d₀*(r i+1)^k₀ ≤ slot by omega)

end
end OwfCommit.V19BranchProofBudget
