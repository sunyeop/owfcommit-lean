import OwfCommit.Recording.Construction.Branch
import OwfCommit.Recording.ResponseSampler.Loop
import OwfCommit.Extraction.HonestSuffix.Code
import OwfCommit.Circuits.RowSynthesis.Codec

/-!
The two uniformity conditions for an emitted row concern only the positions and widths
attained by the recursive branch.
-/
namespace OwfCommit.BranchCircuitData

open ClassicalInteraction
open StackProgramCode (Word)
open MeasuredProgramPlan (Plan)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop atTick update inside done)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open HonestSuffixCode (Point point)
open RecorderConstructionNode (Row)
open RecorderConstructionBranch (Body)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly)
open ResponseSamplerData (Access Serves)
open RowSynthesisCodec (output)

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
end OwfCommit.BranchCircuitData
