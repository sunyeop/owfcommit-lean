import OwfCommit.Simulation.Coherent.Pad

/-! One uniformly emitted layer stores exactly the unnormalized quantum branch for each measured environment. Invalid commands act trivially. -/
namespace OwfCommit.CoherentSimulationColumn

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open VerifierInputWalk (Steps)
open VerifierInputLoad (instructions gatesOf cast_raw)
open CHVStartupWirePadding (pairBasis pairBasis_apply padWord run_pad_entry)
open RoundSchedulePlan (pad bytes Plan)
open SharedOpening (Word)
open ProverResponseLaw (insert)
open CanonicalFlagCoordinates (basis_append_val)
open GateStream (rawStep)
open scoped Classical
open CoherentSimulationPad (zeros memory port port_basis port_inj ports widen widened_code entry slice pad_index)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry
  OwfCommit.NativeResponseSectors.insert_mul_outside from OwfCommit.Extraction.NativeResponseSectors

variable {p d k m : ℕ}

theorem column (dim : 2^p = d) (W : Word d d) (blank : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (fit : W.env ≤ k) :
    run (widen dim W fit) * insert (port dim (zeros k)) =
      ∑ a : Fin (2^W.env), insert (port dim (pad k ((basis W.env).symm a))) * slice W a := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le fit
  ext b j : 1
  obtain ⟨v,i,rfl⟩ := ports dim b
  obtain ⟨⟨a,w⟩,e⟩ := (pairBasis W.env s).surjective (basis _ v)
  have addr : port dim v i = pairBasis p (W.env+s) (Fin.cast dim.symm i,pairBasis W.env s (a,w)) :=
    (congrArg (fun l => pairBasis p (W.env+s) (Fin.cast dim.symm i,l)) e).symm
  rw [OwfCommit.NativeResponseSectors.multiply_insert,addr,entry dim W blank,← addr,Matrix.sum_apply]
  have outside (z : Fin (2^W.env)) (ne : (a,w) ≠ (z,0)) :
      port dim v i ∉ Set.range (port dim (pad (W.env+s) ((basis W.env).symm z))) := by
    rintro ⟨u,eq⟩
    have eqv := (port_inj eq).1
    rw [← eqv,pad_index] at e
    exact ne ((pairBasis W.env s).injective e)
  rw [Finset.sum_eq_single a]
  · by_cases h : w = 0
    · subst w
      have same : v = pad (W.env+s) ((basis W.env).symm a) :=
        (basis _).injective (e.symm.trans (pad_index ..).symm)
      rw [same,OwfCommit.NativeResponseSectors.insert_mul_entry,ite_eq_left rfl]
    · rw [ite_eq_right h,OwfCommit.NativeResponseSectors.insert_mul_outside _ _ _ _ (outside a (by simp [h]))]
  · intro z _ ne
    exact OwfCommit.NativeResponseSectors.insert_mul_outside _ _ _ _ (outside _ (by simp [ne.symm]))
  · simp

open GateStreamCodeLayer (sizeOfBank layer)
open GateStreamCodeLaw (program execution)
open AdaptiveInstructionLayer (sector)
open private OwfCommit.NPLocalResponse.insert_comp from OwfCommit.Arguments.Provers.LocalResponse

abbrev recorded (dim : 2^p = d) (v : Bits k) (m : ℕ) (c : List RawStep) :=
  (port dim v).trans (sector (p+k) (program (p+k) m c))

theorem select (dim : 2^p = d) (W : Word d d) (blank : ∀ j, W.blank j = finProdFinEquiv (j,0))
    (fit : W.env ≤ k) (bound : W.gates.length ≤ m) :
    run (layer (p+k) m) * insert (recorded dim (zeros k) m (instructions W)) =
      ∑ a : Fin (2^W.env),
        insert (recorded dim (pad k ((basis W.env).symm a)) m (instructions W)) * slice W a := by
  have le : (widen dim W fit).length ≤ m := by
    have same := congrArg List.length (widened_code dim W fit)
    simp only [instructions,List.length_map] at same
    exact same.trans_le bound
  have sel := execution (widen dim W fit) m le
  rw [widened_code] at sel
  unfold recorded
  simp only [← OwfCommit.NPLocalResponse.insert_comp]
  rw [← Matrix.mul_assoc,sel,Matrix.mul_assoc,column dim W blank fit,Matrix.mul_sum]
  simp only [Matrix.mul_assoc]

theorem idle (dim : 2^p = d) (k m : ℕ) :
    run (layer (p+k) m) * insert (recorded dim (zeros k) m []) =
      insert (recorded dim (zeros k) m []) := by
  have sel := execution ([] : Steps (p+k)) m (Nat.zero_le _)
  simp only [List.map_nil,run,Matrix.mul_one] at sel
  rw [recorded,← OwfCommit.NPLocalResponse.insert_comp,← Matrix.mul_assoc,sel]

end

end OwfCommit.CoherentSimulationColumn
