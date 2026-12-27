import OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayer

/-! A width-indexed dictionary of all valid addressed opcodes and adjoints.
The largest opcode has three addresses, giving a cubic bound. -/
namespace OwfCommit.AdaptiveInstructionLayerDictionary

open Matrix SimulatorCost FiniteGateSet
open OpeningControlledGate (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private def pair (q : ℕ) : Fin (q*q) ≃ Fin q × Fin q := finProdFinEquiv.symm

private def triple (q : ℕ) : Fin (q*(q*q)) ≃ Fin q × (Fin q × Fin q) :=
  finProdFinEquiv.symm.trans ((Equiv.refl (Fin q)).prodCongr (pair q))

private def candidates (q : ℕ) : List Raw :=
  List.ofFn (fun i : Fin q => Raw.h i) ++ List.ofFn (fun i : Fin q => Raw.t i) ++
    List.ofFn (fun i : Fin q => Raw.x i) ++ List.ofFn (fun i : Fin (q*q) => Raw.cnot (pair q i).1 (pair q i).2) ++
    List.ofFn (fun i : Fin (q*(q*q)) => Raw.toffoli (triple q i).1 (triple q i).2.1 (triple q i).2.2)

private theorem candidates_complete {q : ℕ} (g : Local q) : g.raw ∈ candidates q := by
  cases g with
  | h i => simp [candidates,Local.raw]
  | t i => simp [candidates,Local.raw]
  | x i => simp [candidates,Local.raw]
  | cnot a b different =>
    have h : Raw.cnot a b ∈ List.ofFn (fun i : Fin (q*q) => Raw.cnot (pair q i).1 (pair q i).2) :=
      List.mem_ofFn.mpr ⟨(pair q).symm (a,b),by simp⟩
    simp only [Local.raw,candidates,List.mem_append,h,true_or,or_true]
  | toffoli a b c ab ac bc =>
    have h : Raw.toffoli a b c ∈
        List.ofFn (fun i : Fin (q*(q*q)) => Raw.toffoli (triple q i).1 (triple q i).2.1 (triple q i).2.2) :=
      List.mem_ofFn.mpr ⟨(triple q).symm (a,b,c),by simp⟩
    simp only [Local.raw,candidates,List.mem_append,h,or_true]

def rawCandidates (q : ℕ) : List RawStep :=
  (candidates q).map (fun g => ⟨g,false⟩) ++ (candidates q).map (fun g => ⟨g,true⟩)

theorem rawCandidates_length (q : ℕ) : (rawCandidates q).length = 2*(3*q+q*q+q*(q*q)) := by
  simp only [rawCandidates,List.length_append,List.length_map,candidates,List.length_ofFn]
  omega

/-- Decode exactly the valid ordered instructions. Out-of-model repeated
addresses in the overcount are dropped by the existing decoder. -/
def instructions (q : ℕ) : List (Step gates (2^q)) := (rawCandidates q).filterMap (decodeStep q)

theorem instructions_length (q : ℕ) : (instructions q).length ≤ 2*(3*q+q*q+q*(q*q)) := by
  rw [← rawCandidates_length]
  exact List.length_filterMap_le ..

theorem instructions_complete {q : ℕ} (s : Step gates (2^q)) : s ∈ instructions q := by
  obtain ⟨⟨w,dim,g⟩,inverse⟩ := s
  have same : w = q := Nat.pow_right_injective Nat.one_lt_two dim
  subst w
  change stepOf g inverse ∈ (rawCandidates q).filterMap (decodeStep q)
  apply List.mem_filterMap.mpr
  refine ⟨⟨g.raw,inverse⟩,?_,decodeStep_raw g inverse⟩
  have present := candidates_complete g
  cases inverse
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨g.raw,present,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨g.raw,present,rfl⟩)

def entry (q : ℕ) (i : Fin (instructions q).length) : Word q := [(instructions q).get i]

/-- Use one-hot instruction choices in a polynomial-size physical layer. -/
def layer (q : ℕ) : Word (q+(instructions q).length+2) :=
  AdaptiveInstructionLayer.word (entry q)

theorem layer_length (q : ℕ) : (layer q).length ≤ 132*(3*q+q*q+q*(q*q)) := by
  have h := AdaptiveInstructionLayer.word_length (entry q)
  simp [entry] at h
  exact h.trans (by have := instructions_length q; omega)

theorem layer_oneHot (q : ℕ) (i : Fin (instructions q).length) :
    let E := ProverResponseLaw.insert (AdaptiveInstructionLayer.sector q (AdaptiveInstructionLayer.oneHot i))
    run (layer q) * E = E * step ((instructions q).get i) := by
  simpa [layer,entry,run] using AdaptiveInstructionLayer.oneHot_initialized (entry q) i

end OwfCommit.AdaptiveInstructionLayerDictionary
