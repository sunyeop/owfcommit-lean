import V19RecordProofPair
import V19RecordProofKitUniform

namespace OwfCommit.V19RecordProofKit

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19TargetProofSchedule (Num)
open V19ResponderProofData (Access Serves)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open V19AdaptiveProofTrial (Device Built)
open V19SlotProofCompare (cost)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem pad_code {p n j : ℕ} (D : Device p n) (h : D.j ≤ j) :
    (V19SlotProofPad.word (p := p) rfl D.word h).map rawStep = D.word.map rawStep := by
  rw [V19SlotProofPad.word,V19CoherentProofPad.widened_code]
  exact V19DecodeProofLoad.cast_raw (V19SlotProofBare.eqDim D.j (p := p) rfl) D.word

variable {X : Type} {r p j g n k : X → ℕ} {u : X → Word}
  {D : ∀ i, Device (p i) (n i)} {E : ∀ i, Device (p i) 1}
  (left : ∀ i, (D i).j ≤ j i) (right : ∀ i, (E i).j ≤ g i)
  (J : ∀ i, 128*(D i).word.length + (2*j i+(j i+1)^3) ≤ k i)
  (G : ∀ i, 128*(E i).word.length + (2*g i+(g i+1)^3) ≤ k i)
  (freeJ : ∀ i, 2*(j i+2) ≤ k i) (freeE : ∀ i, 2*(g i+2) ≤ k i)
  (time : ∀ i, cost (n i+1) ≤ k i)

theorem uniform (P : Num r u p) (L : Num r u j) (R : Num r u g) (K : Num r u k)
    (N : Num r u n) (A : Built r u D) (B : Built r u E) :
    Uniform r u (fun i => pair (D i) (E i) (left i) (right i) (J i) (G i)
      (freeJ i) (freeE i) (time i)) := by
  refine ⟨P,L,R,K,N,⟨_,A.offset,fun i => (D i).fits.trans (left i),
    fun i => (D i).span⟩,?_,?_,?_⟩
  · exact V19RoutineProofSum.numEq B.offset fun i => ((E i).span 0).symm
  · change Commands r u (fun i =>
      (V19SlotProofPad.word (p := p i) rfl (D i).word (left i)).map rawStep)
    simp only [pad_code]
    exact A.commands
  · change Commands r u (fun i =>
      (V19SlotProofPad.word (p := p i) rfl (E i).word (right i)).map rawStep)
    simp only [pad_code]
    exact B.commands

end
end OwfCommit.V19RecordProofKit
