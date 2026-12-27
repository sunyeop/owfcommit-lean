import OwfCommit.Circuits.ControllerBounds.Padding
import OwfCommit.Machines.WordAlgorithms.Gather

/-! Bounded binary controls and transcripts give finite physical context sets. -/
namespace OwfCommit.ControllerBoundFibres

open ClassicalInteraction ControllerBoundPadding
open WordAlgorithmTrace (body record body_injective body_cons)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem bytes (t : Transcript) : cost t = (record t).length := by
  have size : (body t).length =
      (t.map fun e => 2*e.1.length+1+(2*e.2.length+1)).sum := by
    induction t with
    | nil => rfl
    | cons e t ih =>
      simp only [body_cons,List.length_append,GraphWire.frame_length,ih,
        List.map_cons,List.sum_cons]
      omega
  rw [cost,WordAlgorithmGather.size_record,size]

theorem words (L : ℕ) : {x : Message | x.length ≤ L}.Finite := by
  let encode : (Σ i : Fin (L+1), Fin i.val → Bool) → Message := fun z => List.ofFn z.2
  refine (Set.finite_range encode).subset ?_
  intro x h
  exact ⟨⟨⟨x.length,Nat.lt_succ_of_le h⟩,x.get⟩,List.ofFn_get x⟩

theorem histories (L : ℕ) : {t : Transcript | cost t ≤ L}.Finite := by
  refine ((words L).preimage body_injective.injOn).subset ?_
  intro t h
  change cost t ≤ L at h
  rw [bytes,WordAlgorithmGather.size_record] at h
  change (body t).length ≤ L
  omega

theorem sources (L : ℕ) : {x : Transcript × Message | sourceCost x ≤ L}.Finite := by
  refine ((histories L).prod (words L)).subset ?_
  rintro ⟨t,c⟩ h
  change cost t + length c ≤ L at h
  rw [message] at h
  exact ⟨show cost t ≤ L by omega,show c.length ≤ L by omega⟩

theorem masks (L : ℕ) : {x : Transcript × Message × Message | maskCost x ≤ L}.Finite := by
  refine ((histories L).prod ((words L).prod (words L))).subset ?_
  rintro ⟨t,m,c⟩ h
  change cost t + m.length + length c ≤ L at h
  rw [message] at h
  exact ⟨show cost t ≤ L by omega,show m.length ≤ L by omega,show c.length ≤ L by omega⟩

theorem source_iff (n : ℕ) (S : Finset (Transcript × Message)) (t : Transcript) (c : Message) :
    (t,c) ∈ source n S ↔ (record t).length + c.length ≤ limit n sourceCost S := by
  rw [source,stock_iff sources]
  simp only [sourceCost,message,bytes]

theorem mask_iff (n : ℕ) (S : Finset (Transcript × Message × Message))
    (t : Transcript) (m c : Message) :
    (t,m,c) ∈ mask n S ↔ (record t).length + m.length + c.length ≤ limit n maskCost S := by
  rw [mask,stock_iff masks]
  simp only [maskCost,message,bytes]

end

end OwfCommit.ControllerBoundFibres
