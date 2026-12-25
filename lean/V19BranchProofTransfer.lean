import V19BranchProofNative
import V19BranchProofLocal

/-! The recorded system and the ordinary sender can share a row.
Each unused label only needs an observable in the corresponding
relation, obtainable from the same emitter at its own finite width. -/
namespace OwfCommit.V19BranchProofTransfer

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

open V19CampaignProofNode (Nodes action)
open V19BranchProofNative (fields body charge limit Enough growth span)
open V19BranchProofLocal (Covers)
open V19BranchProofScope (possible)
open V19ResponderProofLink (Relation Live)
open V19PivotProofBanksAction (nodes)
open V19EmitProofPlan (space space_le)

variable {D n k off b m w z : ℕ} {coin : Coin}
local notation "sender" => V19UniformSender.interpreter.circuit P A n
local notation "guard" => (V19Abort.rule I.wire f).valid n

def codeLength (q : Point) := (point q).length

def Transfers (I : Index F) (f : FunctionFamily d) (P : BitProtocol) (A : Program)
    (n off : ℕ) (coin : Coin) (b : ℕ) (hb : 0 < b) (R : Relation D (memory A n)) (N : Nodes Point D) : Prop :=
  ∀ pos c q use y {slot : ℕ} (p : Plan (Option (Row Point c)) (memory A n) slot),
    Live Eq Eq id p 1 (action (nodes (V19UniformSender.interpreter.circuit P A n)
      ((V19Abort.rule I.wire f).valid n) off coin b hb) pos c q use y) →
    Live R R id p 1 (action N pos c q use y)

theorem covers (cut : Fin (m+1)) (hb : 0 < b)
    (E : Enough hf C W P A n k off coin b m w z) {R : Relation D (memory A n)}
    {N : Nodes Point D} (T : Transfers I f P A n off coin b hb R N) :
    Covers codeLength R N (body hf C W P A n k off coin b) 1 cut.val (w+(m-cut.val)) 0
      (limit A n m w z) (charge A n (w+m)) := by
  constructor
  · intro pos c _ q use y
    let Z := fields n off pos c q
    exact possible (T pos c q use y _ (V19EmitProofPlan.live hf C W P A Z coin b use y
      (space hf C W P A Z coin b) hb le_rfl))
  · intro pos c reach q H use y
    have sum := span (Nat.le_of_lt_succ cut.isLt) reach
    have small := E.row pos c sum q H use y
    let Z := fields n off pos c q
    exact ⟨V19EmitProofPlan.bounded hf C W P A Z coin b use y k small,
      T pos c q use y _ (V19EmitProofPlan.live hf C W P A Z coin b use y k hb
        ((space_le hf C W P A Z coin b use y).trans small)),
      growth hf C W P A n k off coin b (w+m) pos c sum q use y⟩

end
end OwfCommit.V19BranchProofTransfer
