import OwfCommit.Extraction.BranchCircuits.Native
import OwfCommit.Extraction.BranchCircuits.Local

/-! The recorded system and the ordinary sender can share a row.
Each unused label only needs an observable in the corresponding
relation, obtainable from the same emitter at its own finite width. -/
namespace OwfCommit.BranchCircuitTransfer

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

open RecorderConstructionNode (Nodes action)
open BranchCircuitNative (fields body charge limit Enough growth span)
open BranchCircuitLocal (Covers)
open BranchCircuitScope (possible)
open ResponseSamplerLink (Relation Live)
open PivotCircuitBanksAction (nodes)
open RowSynthesisPlan (space space_le)

variable {D n k off b m w z : ℕ} {coin : Coin}
local notation "sender" => SenderMachine.interpreter.circuit P A n
local notation "guard" => (ExchangeGrammar.rule I.wire f).valid n

def codeLength (q : Point) := (point q).length

def Transfers (I : Index F) (f : FunctionFamily d) (P : BitProtocol) (A : Program)
    (n off : ℕ) (coin : Coin) (b : ℕ) (hb : 0 < b) (R : Relation D (memory A n)) (N : Nodes Point D) : Prop :=
  ∀ pos c q use y {slot : ℕ} (p : Plan (Option (Row Point c)) (memory A n) slot),
    Live Eq Eq id p 1 (action (nodes (SenderMachine.interpreter.circuit P A n)
      ((ExchangeGrammar.rule I.wire f).valid n) off coin b hb) pos c q use y) →
    Live R R id p 1 (action N pos c q use y)

theorem covers (cut : Fin (m+1)) (hb : 0 < b)
    (E : Enough hf C W P A n k off coin b m w z) {R : Relation D (memory A n)}
    {N : Nodes Point D} (T : Transfers I f P A n off coin b hb R N) :
    Covers codeLength R N (body hf C W P A n k off coin b) 1 cut.val (w+(m-cut.val)) 0
      (limit A n m w z) (charge A n (w+m)) := by
  constructor
  · intro pos c _ q use y
    let Z := fields n off pos c q
    exact possible (T pos c q use y _ (RowSynthesisPlan.live hf C W P A Z coin b use y
      (space hf C W P A Z coin b) hb le_rfl))
  · intro pos c reach q H use y
    have sum := span (Nat.le_of_lt_succ cut.isLt) reach
    have small := E.row pos c sum q H use y
    let Z := fields n off pos c q
    exact ⟨RowSynthesisPlan.bounded hf C W P A Z coin b use y k small,
      T pos c q use y _ (RowSynthesisPlan.live hf C W P A Z coin b use y k hb
        ((space_le hf C W P A Z coin b use y).trans small)),
      growth hf C W P A n k off coin b (w+m) pos c sum q use y⟩

end
end OwfCommit.BranchCircuitTransfer
