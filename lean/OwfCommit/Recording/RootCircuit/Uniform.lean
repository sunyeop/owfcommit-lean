import OwfCommit.Recording.RootCircuit.Draw
import OwfCommit.Recording.RepairOperations.Uniform
import OwfCommit.Recording.ResponseSampler.Compose

/-! Efficient generation of the three fair measurement words. A
controller sees only the sampled bits used to construct the receiver tape. -/
namespace OwfCommit.RootCircuitUniform

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub
open MeasuredProgramPlan (Plan)
open ResponseSamplerData (Serves Access)
open ResponseSamplerCompose (thenDo)
open RootCircuitPlan (pick)
open RootCircuitDraw (draw sample)
open TrialSubspace (Run)
open ProverInitializationTape (Tape)
open ProverInitializationScript (readout)
open FiniteGateSet (basis)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r k p w l : X → ℕ} {u : X → Word}
  {α β : X → Type} {enc : ∀ x, β x → Word}

theorem pick_bits (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (W : Computes r u (digits w)) :
    Serves r u (fun x => pick (p x) (k x) (w x)) (fun _ => 1)
      (fun x i => List.ofFn ((basis (w x)).symm i)) := by
  constructor
  · intro Y s v a h H A _
    have T : Tape s v h := ⟨H.get K,A.count,A.data⟩
    exact (ProverInitializationAccess.tape H.fit (H.get P) (H.get W) T).gates
  · intro Y s v a h H A _
    have T : Tape s v h := ⟨H.get K,A.count,A.data⟩
    exact T.read H.fit (H.get W)

theorem draw_bits (fit : ∀ x, w x ≤ k x) (decode : ∀ x, Bits (w x) → α x)
    (Q : ∀ x, α x → Run (β x) (2^p x) (k x) (l x))
    (input : Fits r u) (P : Computes r u (digits p)) (K : Computes r u (digits k))
    (W : Computes r u (digits w))
    (next : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
      (z : ∀ y, Bits (w (a y))), Access r u s v a →
        Computes s v (fun y => List.ofFn (z y)) →
        Serves s v (fun y => (Q (a y) (decode (a y) (z y))).plan)
          (fun y => l (a y)) (fun y => enc (a y))) :
    Serves r u (fun x => (draw (fit x) (decode x) (Q x)).plan)
      (fun x => 1+l x) enc := by
  refine thenDo (m := l) (b := enc)
    (fun x i => (Q x (decode x ((basis (w x)).symm i))).plan)
    (pick_bits P K W) K (number input 1) ?_
  intro Y s v a h H _ _ D
  exact next a (fun y => (basis (w (a y))).symm (readout (w (a y)) (h y))) H D

end
end OwfCommit.RootCircuitUniform
