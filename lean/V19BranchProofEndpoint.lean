import V19BranchProofSchedule
import V19EmitProofEndpoint

/-! Uniform synthesis of the full padded query, using the concrete
pivot circuits and the honest continuation. -/
namespace OwfCommit.V19BranchProofEndpoint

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
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open V19BranchProofNative (Enough ticks query)
open V19BranchProofWindow (Generates)
open V19SourceExtraction (pivots labelWidth)
open V19EmitProofRows (coin)
open V19PropagateProof (precision precision_pos)
open V19ProtectedMiss (sitesAt)
open V19JobProofSource (selected)
open V19MarkedDecomposition (componentCopies)
open V19TargetProofSchedule (Num)
open V19RoutineProofMul (power)

variable (cfg : V19CHVDiscreteCut.Parameters) (t : ℕ)
    {X : Type} {r n k z : X → ℕ} {u : X → Word}
    (h : ∀ x, (V19Grid.schedule I.wire f).normal (n x) = true)

local notation "sched" => V19Grid.schedule I.wire f
local notation "M" => (fun x => pivots (n x) (d (n x)))
local notation "L" => (fun x => V19Parameters.output (n x) 0)
local notation "Z₀" => (fun x => coin cfg (h x))
local notation "R₀" => (fun x => precision (M x) (n x) t)

theorem generates : Generates hf C W P A := by
  intro X r u z c b k use y H R U Y K
  exact V19EmitProofEndpoint.serves hf C W P A (z := z) (c := c) (k := k)
    (use := use) (y := y) H R U Y K

variable (cut : ∀ x, Fin (pivots (n x) (d (n x)) + 1))

variable {c : ∀ x, Fin ((V19Grid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((V19Grid.schedule I.wire f).repetitionsPred (n x)+1)}
    {site : ∀ x, Fin (sitesAt I f (n x))}
    {q : X → Point} {y : ∀ x, Bits (labelWidth (n x) (d (n x)))}

local notation "offset" => (fun i => selected I f (n i)
  (componentCopies sched (n i) (c i) (j i)) (site i))

theorem serves {left right : X → ℕ}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Site : Num r u (fun x => (site x).val)) (Cut : Num r u (fun x => (cut x).val))
    (Q : Computes r u (fun x => point (q x))) (Y : Computes r u (fun x => List.ofFn (y x)))
    (J : Num r u left) (G : Num r u right) :
    Serves r u (fun i => V19FlowProofExtend.extend (left i) (right i)
      (query hf C W P A (n i) (k i) (offset i) (Z₀ i) (R₀ i)
        (M i) (L i) (cut i) (q i) (y i))) (fun i => ticks (M i) (cut i).val)
      (fun _ => encode payload) :=
  V19BranchProofSchedule.padded hf C W P A cfg t h cut (c := c) (j := j) (site := site)
    (q := q) (y := y) (generates hf C W P A) input N K D B Site Cut Q Y J G

end
end OwfCommit.V19BranchProofEndpoint
