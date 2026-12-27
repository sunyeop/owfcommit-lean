import OwfCommit.Circuits.AdaptiveTrials.TrialData
import OwfCommit.Recording.TrialWires.Compare
import OwfCommit.Recording.TrialSubspace.Words

/-! A uniform limit for the padded gate list and coarse comparison. -/
namespace OwfCommit.TrialSubspaceKit

open StackProgramCode (Word)
open AdaptiveTrialData (Built Device)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmMul
open WordAlgorithmSum (numEq)
open GateStream (rawStep)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r p q j : X → ℕ} {u : X → Word} {D : ∀ i, Device (p i) (q i)}

theorem cost (fit : Fits r u) (_P : Computes r u (digits p))
    (Q : Computes r u (digits q)) (J : Computes r u (digits j)) (H : Built r u D) :
    ∃ B, Computes r u (digits B) ∧ ∀ i,
      128*(D i).word.length + (2*j i+(j i+1)^3) ≤ B i ∧
      TrialWireCompare.cost (q i+1) ≤ B i := by
  have count : Computes r u (digits fun i => (D i).word.length) :=
    numEq (WordAlgorithmSequence.count fit H.commands) (fun _ => List.length_map _)
  have one := number fit 1
  have cost₁ := plus fit (times fit (number fit 128) count)
    (plus fit (times fit (number fit 2) J) (power fit (plus fit J one) 3))
  have cost₂ := plus fit (times fit (number fit 4) (plus fit Q one))
    (power fit (plus fit (plus fit Q one) one) 3)
  exact ⟨_,plus fit cost₁ cost₂,fun _ => ⟨Nat.le_add_right _ _,Nat.le_add_left _ _⟩⟩

end
end OwfCommit.TrialSubspaceKit
