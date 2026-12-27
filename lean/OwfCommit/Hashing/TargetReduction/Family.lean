import OwfCommit.Hashing.TargetReduction.Packet

/-! The concrete public hash satisfies the one-query reduction inequality, for every response distribution and every target. -/
namespace OwfCommit.TargetReductionFamily

open TargetReductionLinear TargetReductionConcentration TargetReductionThreshold TargetReductionBucket TargetReductionBound TargetReductionEncoding TargetReductionAdapt TargetReductionChain TargetReductionParallel TargetReductionPacket
open NativeTargetHash (pack)
open TwoPhaseCommitment (splitTape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {v : ℕ} (g : Bits v → Bits v)

theorem selected (h : Thin g) (n : ℕ) :
    ∃ j : Fin (guesses v n), (column g n j).Bound g (6*rate (n+1)) := by
  obtain ⟨i,B,sep⟩ := choose_threshold g h (Nat.succ_pos n)
  refine ⟨(position v n).symm (i,B),?_⟩
  unfold column
  rw [Equiv.apply_symm_apply]
  exact full_bound g i B sep

theorem combine {a m k : ℕ} {I : Type} [Fintype I]
    (t : Fin a → Trial v (Bits k) (Bits (m+1)) (Bits m) I)
    (L : ℕ) {e : ℝ} (j : Fin a) (h : (t j).Bound g e) :
    (widen (parallel fun j => chain (t j) L)
      ((rows a (pack (m := L) (d := k)).symm).trans withUnit)
      ((splitTape m L).trans withUnit) (withUnit.symm.trans pack)).Bound g (L*e) := by
  have c : (chain (t j) L).Bound g (L*e) := TargetReductionChain.secure (t j) h L
  have p : (parallel fun i => chain (t i) L).Bound g (L*e) := TargetReductionParallel.secure (fun i => chain (t i) L) j c
  intro C inst law z x
  exact TargetReductionAdapt.secure (g := g) (e := L*e) (parallel fun j => chain (t j) L)
    ((rows a (pack (m := L) (d := k)).symm).trans withUnit)
    ((splitTape m L).trans withUnit) (withUnit.symm.trans pack) p law z x

theorem secure (h : Thin g) (n : ℕ) : (family g n).Bound g (cost v n) := by
  obtain ⟨j,ok⟩ := selected g h n
  exact combine g (column g n) (depth v n) j ok

end
end OwfCommit.TargetReductionFamily
