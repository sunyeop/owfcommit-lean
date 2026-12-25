import V19AdaptiveProofTrialData
import V19AdaptiveProofTrialLayout

/-! The zero-coin realization has exactly the fine paths of the input
plan. Transport its columns through the memory port and the wire
permutation, keeping the whole output string readable. -/
namespace OwfCommit.V19AdaptiveProofTrialRecord

open Matrix ClassicalInteraction SimulatorCost V19FiniteGateSet
open V19FlowProofPlan V19MotionProof V19FreshProofHistory
open V19FreshProofReorder (word columns_at suffix suffix_bit)
open V19FreshProofVerdict (controller raw raw_columns)
open V19FreshProofFine (fine index)
open V19PathProofSpec (start finish Realization)
open V19CoherentProofPad (port zeros)
open V19AdaptiveProofTrialData (Device Tagged)
open ProverResponseLaw (insert)
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {p q d k t : ℕ} (c : ℕ) (W : V19PhysicalWorkspace.Program (2^(p+c)))
    (line : Fin q ↪ Fin W.bits) (base : ℕ) (span : ∀ i, (line i).val = base+i.val)
    (space : base+q ≤ W.bits)

def device : Device p q where
  j := c+(W.bits+2)
  word := word c W
  read := ⟨fun i => Fin.natAdd c (Fin.castAdd 2 (line i)), by
    intro i j h
    apply line.injective
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  base := c+base
  span := by
    intro i
    change c+(line i).val = c+base+i.val
    rw [span,Nat.add_assoc]
  fits := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add (Nat.le_refl c) (space.trans (Nat.le_add_right _ _))

variable {X : Type} [Fintype X] (P : Plan X (2^(p+c)) k)
    (R : Realization W (controller P (fun _ => true)) t)
    (code : X → Bits q)

theorem record (read : ∀ x h, h.length=t →
      (PermutationDecoder.binary W.bits).symm (R.labels x h) ∘ line = code (P.output h))
    (dim : 2^p = d) (I : Instrument X d) (ok : Exact (port dim (zeros c)) P t I) :
    Tagged (device c W line base span space) dim (fine P (port dim (zeros c)) t I ok) code := by
  let e := port dim (zeros c)
  let tag : Fine P t ↪ Fin (2^W.bits) := raw P (fun _ => true) R
  have hword : run W.forward * insert (e.trans (start W)) =
      ∑ a, insert (e.trans (finish W (tag a))) * small P e t a := by
    rw [← OwfCommit.V19NPLocalResponse.insert_comp,← Matrix.mul_assoc,
      raw_columns P (fun _ => true) R,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.mul_assoc,V19FreshProofForward.path_map P e I ok,
      ← Matrix.mul_assoc,OwfCommit.V19NPLocalResponse.insert_comp]
  let packed := tag.trans (suffix c W.bits)
  refine ⟨V19FreshProofFine.code P e t I packed ok,?_,?_⟩
  · exact V19FreshProofFine.recorded P e t I ok packed dim (word c W)
      (columns_at c dim W tag _ hword)
  · intro x j
    let a := index P t x j
    have len := V19PathProofColumns.length_history
      (P := controller P (fun _ => true)) (t := t) ⟨default,a.val⟩
    funext i
    change suffix c W.bits (tag a.val) (Fin.natAdd c (Fin.castAdd 2 (line i))) = _
    rw [suffix_bit]
    exact (congrFun (read default _ len) i).trans (congrFun (congrArg code a.property) i)

end
end OwfCommit.V19AdaptiveProofTrialRecord
