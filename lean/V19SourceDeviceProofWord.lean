import V19SourceDeviceProofPhysical

/-! Forget the index and attach the verified public word. The same
two-sector read now has the root terminal observable. -/
namespace OwfCommit.V19SourceDeviceProof
open V19MotionProof (ipull ipull_readout)
open V19HeavyWitnessInstrument (fine)
open V19SecondReadout Matrix V19ReadInstrument V19PublicKey
open V19NativeTrial (terminalEffect wordEffect)
open V19EndProofEffects (obs factors)
open EdgeDephasing (selectionProjector)
open TwoPhaseCommitment
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ}
    {i : Fin (A.copies.count n)} {T : OpeningTest}
    (D : V19SecondReadout.Row A R n i T)
    {m : ℕ} {Y X : Type} [Fintype Y] [Fintype X]
    (B : V19PhysicalReadout.Dilation T.dim)
    (pre : OutputChannel.Channel m T.dim) (blank : Fin m)
    (word : Option Y) (test : Option Y → Bool) (none : test Option.none = false)

include none in
theorem read_word :
    ipull (((terminal D B word).afterChannel pre).asInstrument blank) (obs test) =
      pre.pullback (if test word then terminalEffect D B else 0) := by
  let V := (terminal D B word).afterChannel pre
  have eq : ipull (V.asInstrument blank) (obs test) =
      ∑ y, if test y then V.effect y else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    cases h : test y
    · simp [obs,h]
    · simpa only [obs,h,ite_true,Matrix.mul_one] using V.asInstrument_effect blank y
  rw [eq,factors pre (terminal D B word) test]
  apply congrArg pre.pullback
  simp only [Fintype.sum_option,none,Bool.false_eq_true,ite_false,zero_add,terminal_effect]
  cases word with
  | none => simp [wordEffect,none]
  | some y =>
    rw [Finset.sum_eq_single y]
    · simp [wordEffect]
    · intro x _ ne
      simp [wordEffect,ne]
    · simp

def wordOf (word : Option Y) (x : Option X) : Option Y :=
  x.bind (fun _ => word)

include none in
theorem project_word (label : Bool × Fin (Row.space B) → X) :
    ipull (RecorderMarginals.readout (((fine D B).afterChannel pre).asInstrument blank)
      (Option.map label)) (obs test ∘ wordOf word) =
      ipull (((terminal D B word).afterChannel pre).asInstrument blank) (obs test) := by
  rw [read_word D B pre blank word test none]
  refine Eq.trans (fine_row D B pre blank (Option.map label) (test ∘ wordOf word) none) ?_
  apply congrArg pre.pullback
  simp only [Function.comp_apply,Option.map_some,wordOf,Option.bind_some]
  cases h : test word
  · simp [selectionProjector]
  · have id : selectionProjector (fun _ : Fin (Row.space B) => true) = 1 := by
      ext i j : 1
      simp [selectionProjector,diagonal_apply,Matrix.one_apply]
    simp only [ite_true,id,Matrix.mul_one,terminalEffect]

end
end OwfCommit.V19SourceDeviceProof
