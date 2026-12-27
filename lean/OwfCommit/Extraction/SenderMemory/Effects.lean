import OwfCommit.Extraction.SenderMemory.Dilation
import OwfCommit.Recording.ResponseSampler.Embed

/-! Push a test on the reported word back across the coordinate read.
The rejected coordinates carry no value when the test rejects failure. -/
namespace OwfCommit.SenderMemoryEffects
open ClassicalInteraction Matrix UniformCollisionReadout
open OpeningReadout ReadInstrument PhysicalReadout PublicHashKey
open HeavyParentInstrument EffectBound ResponseSamplerEmbed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.UniformCollisionReadout.coordinate
  OwfCommit.UniformCollisionReadout.keep
  OwfCommit.UniformCollisionReadout.rotated
  OwfCommit.UniformCollisionReadout.readCoordinate_effect from OwfCommit.Binding.Reduction.UniformCollisionReadout
open private OwfCommit.PhysicalReadout.targetBit OwfCommit.PhysicalReadout.word
  from OwfCommit.Circuits.Realization.PhysicalReadout
open private OwfCommit.ReadInstrument.gram from OwfCommit.Recording.Estimates.ReadInstrument

variable {α : Type} {m r s : ℕ}

def obs (test : α → Bool) (x : α) : Operator m := if test x then 1 else 0

theorem test_pull {Y : Type} [Fintype Y] (R : ReadInstrument.Read Y m s)
    (blank : Fin m) (post : Y → α) (test : α → Bool) :
    pull ((Program.ofInstrument (R.asInstrument blank)).continueWith
      (fun y => Program.pure (post y) m)) (obs test) =
      ∑ y, if test (post y) then R.effect y else 0 := by
  rw [pull_continueWith]
  simp only [pull_constant]
  change (∑ y, ∑ j, ((R.asInstrument blank).kraus y j)ᴴ * obs test (post y) *
    (R.asInstrument blank).kraus y j) = _
  refine Finset.sum_congr rfl fun y _ => ?_
  cases h : test (post y)
  · simp [obs,h]
  · simpa only [obs,h,ite_true,Matrix.mul_one] using R.asInstrument_effect blank y

theorem factors {Y : Type} [Fintype Y] (pre : OutputChannel.Channel m r)
    (R : ReadInstrument.Read Y r s) (ok : Y → Bool) :
    (∑ y, if ok y then (R.afterChannel pre).effect y else 0) =
      pre.pullback (∑ y, if ok y then R.effect y else 0) := by
  simp only [Read.afterChannel_effect,OutputChannel.Channel.pullback,Matrix.mul_sum, Matrix.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  cases ok y <;> simp


theorem coordinates (X : Matrix (Fin s) (Fin r) ℂ) (ok : Fin s → Bool) :
    (∑ j : Fin s, if ok j then
      OwfCommit.ReadInstrument.gram
        (Matrix.diagonal (fun k : Fin s => if k = j then (1 : ℂ) else 0) * X) else 0) =
    Xᴴ * EdgeDephasing.selectionProjector ok * X := by
  ext i l : 1
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EdgeDephasing.selectionProjector,Matrix.mul_diagonal]
  by_cases h : ok j = true
  · rw [ite_eq_left h,OwfCommit.ReadInstrument.gram,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,Matrix.diagonal_mul,h,ite_true,mul_one]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro k _ ne
      simp [ne]
  · simp [h]

section Native
set_option autoImplicit false
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {R : PublicStop.Rule} {n : ℕ}
variable {i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)} {T : OpeningTest}

def answerOf (D : OpeningReadout.Row (ProtocolGrid.schedule I.wire f) R n i T)
    (positive : 1 ≤ n) (j : Fin T.dim) : Option (Bits (F.width n)) :=
  ((D.label j).map Prod.snd).map (Equiv.cast (congrArg Bits (ProtocolGrid.inputWidth I.wire f n positive)))

def chosen (D : OpeningReadout.Row (ProtocolGrid.schedule I.wire f) R n i T) (positive : 1 ≤ n) (a : Bits (F.width n)) : Bool :=
  OwfCommit.PhysicalReadout.targetBit D positive a

def pathMatrix (D : OpeningReadout.Row (ProtocolGrid.schedule I.wire f) R n i T) (G : Dilation T.dim)
    (t b : Bool) : Matrix (Fin (T.dim * G.workspace)) (Fin T.dim) ℂ :=
  OwfCommit.UniformCollisionReadout.keep D G t b * OwfCommit.UniformCollisionReadout.rotated D G t b

theorem row (D : OpeningReadout.Row (ProtocolGrid.schedule I.wire f) R n i T) (G : Dilation T.dim)
    (positive : 1 ≤ n) (a : Bits (F.width n)) (pre : OutputChannel.Channel m T.dim)
    (blank : Fin m) (test : Option (Bits (F.width n)) → Bool) (failure : test none = false) :
    pull (rowCode D G positive a pre blank) (obs test) =
      pre.pullback (∑ b : Bool,
        (pathMatrix D G (chosen D positive a) b)ᴴ *
          EdgeDephasing.selectionProjector (test ∘ answerOf D positive ∘ system) *
          pathMatrix D G (chosen D positive a) b) := by
  unfold rowCode
  dsimp only
  rw [test_pull, factors pre (readCoordinate D G (OwfCommit.PhysicalReadout.targetBit D positive a)) (fun out => test
    (out.bind fun z => OwfCommit.PhysicalReadout.word D G positive z.2))]
  apply congrArg pre.pullback
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Option.bind_none,failure,Bool.false_eq_true,ite_false,zero_add,Option.bind_some,
    OwfCommit.UniformCollisionReadout.readCoordinate_effect,physicalKraus]
  exact Finset.sum_congr rfl (fun b _ =>
    coordinates (pathMatrix D G (chosen D positive a) b) (test ∘ answerOf D positive ∘ system))

end Native
end
end OwfCommit.SenderMemoryEffects
