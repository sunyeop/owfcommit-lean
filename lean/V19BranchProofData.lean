import V19CampaignProofBranch
import V19ResponderProofLoop
import V19TailProofCode
import V19EmitProofCodec

/-! The two uniformity obligations for each emitted row apply only to
the positions and widths reached by the recursive branch. -/
namespace OwfCommit.V19BranchProofData

open ClassicalInteraction
open V19StackProofCode (Word)
open V19FlowProofPlan (Plan)
open V19ResponderProofLocal (constant bind)
open V19ResponderProofLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open V19TailProofCode (Point point)
open V19CampaignProofNode (Row)
open V19CampaignProofBranch (Body)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly)
open V19ResponderProofData (Access Serves)
open V19EmitProofCodec (output)

def Reached (m w pos j c : ℕ) : Prop :=
  pos ≤ j ∧ j < pos+m ∧ j+c+1 = pos+(w+m)

theorem reached {m w pos i : ℕ} (hi : i < m) :
    Reached m w pos (pos+i) (w+(m-(i+1))) := by
  unfold Reached
  omega

structure Rows {X : Type} {D k : X → ℕ} (r : X → ℕ) (u : X → Word)
    (B : ∀ x, Body Point (D x) (k x)) (t m w pos : X → ℕ) : Prop where
  code : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (j c : Y → ℕ)
      (q : Y → Point) (b : Y → Bool) (y : ∀ i, Bits (c i+1)),
    Access r u s v a → (∀ i, Reached (m (a i)) (w (a i)) (pos (a i)) (j i) (c i)) →
    Computes s v (digits j) → Computes s v (digits c) →
    Computes s v (fun i => point (q i)) → Computes s v (fun i => [b i]) →
    Computes s v (fun i => List.ofFn (y i)) →
    Serves s v (fun i => B (a i) (j i) (c i) (q i) (b i) (y i)) (fun i => t (a i))
      (fun _ => output)
  growth : ∃ bound : X → ℕ, Poly r bound ∧
    ∀ x j c, Reached (m x) (w x) (pos x) j c →
      ∀ q b y h (z : Row Point c), (B x j c q b y).output h = some z →
        (point z.2.2.1).length ≤ (point q).length + bound x

end
end OwfCommit.V19BranchProofData
