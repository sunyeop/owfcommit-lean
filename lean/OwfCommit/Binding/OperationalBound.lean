import OwfCommit.Recording.Coverage.FrozenBound
import OwfCommit.Binding.ForcedCertificate
import OwfCommit.Binding.Reduction.OriginalGap
import OwfCommit.Trees.ExchangeGrammar
import OwfCommit.Recording.Coverage.ComponentTransfer

/-!
Bound each component of the original sender's distinguishing gap under the public
stopping rule. The bound uses the pending target and the experiment that forces a fresh
word.
-/
namespace OwfCommit.OperationalBound

open NativeSenderOpening PrivateStopping PublicHashKey InstrumentReflection RecorderInstrument
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev R := ExchangeGrammar.rule I.wire f
private abbrev s := (A I f).repetitionsPred n+1

variable {W : ℕ} [NeZero W] {Ω E Y : Type} [Fintype Ω] [Fintype E] [Fintype Y]
  (plan : Fin ((A I f).copies.count n) → Transcript → C.Control → Plan Ω E Y C.memory)
  (decode : Y → Option (Bits (F.width n))) (L : Implementation C) (negate : Bool)
  (positive : 1 ≤ n) (dummy : Bits (F.width n))
  (normal : (A I f).normal n = true) (component : Fin ((A I f).componentsPred n+1))

private abbrev active := componentActive (A I f) n component
private abbrev copy := PendingSelection.copy I f n component
private abbrev choose := PreKeyRecorder.choose (W := W) I f n

/-- The forced word read runs the selected physical continuation from its
pending capture, retaining the public abort and freshness checks. -/
def forcedSuccess (j : Fin (s I f n)) : ℝ :=
  (ForcedCertificate.success (ForcedCertificate.experiment I f C (R I f) n
    (copy I f n component j) L negate positive plan decode (active I f n component) (choose I f n (W := W)))).toReal

/-- The recorded component estimate expressed solely in native target and
unfiltered forced-word trial probabilities. -/
def recordedBound : ℝ :=
  (1/2 : ℝ)^(s I f n)/2 + Real.sqrt ((PendingSelection.padded (s I f n) : ℝ) * W *
    FrozenBound.collision I f C (R I f) n component plan decode L negate positive dummy (W := W) +
    (∑ j, forcedSuccess I f C n plan decode L negate positive component (W := W) j)/2) / 2

include normal in
private theorem fresh_bound (j : Fin (s I f n)) :
    FrozenBound.fresh I f C (R I f) n component plan decode L negate positive (W := W) j ≤
      forcedSuccess I f C n plan decode L negate positive component (W := W) j := by
  have cmp := ForcedCertificate.forced_success_le I f C (R I f) n (copy I f n component j) L negate positive
    plan decode (active I f n component) (choose I f n (W := W)) normal
    (PendingSelection.copy_active I f n component j)
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) cmp

theorem frozen_bound :
    |FrozenBound.stoppedGap I f C (R I f) n component plan decode negate normal (W := W)| ≤
      recordedBound I f C n plan decode L negate positive dummy component (W := W) := by
  have base := FrozenBound.stopped_bound I f C (R I f) n component plan decode L negate positive dummy normal (W := W)
  refine base.trans ?_
  unfold recordedBound
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun j _ => fresh_bound I f C n plan decode L negate positive normal component j)

/-- The signed gap of the selected share test on the original sender. -/
def originalGap : ℝ :=
  let test := OriginalGap.ordinaryTest (C := C) (A I f) n (R I f) negate normal component
  (test false true).toReal - (test true true).toReal

/-- Signed guessing loss at a selected copy's physical pre-key capture. -/
abbrev guessingLoss := ComponentTransfer.guessingLoss I.wire f n plan decode component
  (choose I f n (W := W)) negate normal

def componentBound : ℝ :=
  recordedBound I f C n plan decode L negate positive dummy component (W := W) +
    2 * ∑ j, guessingLoss I f C n plan decode negate normal component (W := W) j

/-- The original sender's signed component gap under the actual public
rule, with the signed losses from the same physical pending captures. -/
theorem component_bound : originalGap I f C n negate normal component ≤
    componentBound I f C n plan decode L negate positive dummy normal component (W := W) := by
  have transferred := ComponentTransfer.ordinaryStopped I.wire f n plan decode component
    (choose I f n (W := W)) negate normal
  change originalGap I f C n negate normal component =
    FrozenBound.stoppedGap I f C (R I f) n component plan decode negate normal (W := W) +
      2 * ∑ j, guessingLoss I f C n plan decode negate normal component (W := W) j at transferred
  rw [transferred,componentBound]
  exact add_le_add ((le_abs_self _).trans
    (frozen_bound I f C n plan decode L negate positive dummy normal component (W := W))) le_rfl

private abbrev P := (R I f).protocol (A I f).copies.protocol

/-- The sum of component estimates bounds the oriented opening gap of the
original stopped sender attack. Either fixed orientation is available. -/
theorem total_bound :
    orient negate ((NativeSenderOpening.test C (P I f) n ((R I f).valid n)).signedGap (P I f) n) ≤
      ∑ component, componentBound I f C n plan decode L negate positive dummy normal component (W := W) := by
  rw [← OriginalGap.ordinary_sum (C := C) (A I f) n (R I f) negate normal]
  apply Finset.sum_le_sum
  intro component _
  exact component_bound I f C n plan decode L negate positive dummy normal component (W := W)

/-- Sample the public component with a binary tape. Padding gives rejection
in either challenge mode, so it contributes zero signed gap. -/
def publicTest (b : Bool) : PMF Bool :=
  PendingSelection.paddedTrial false
    (fun k => OriginalGap.ordinaryTest (C := C) (A I f) n (R I f) negate normal k b)

private abbrev publicCount := PendingSelection.padded ((A I f).componentsPred n+1)

theorem public_gap :
    (publicTest I f C n negate normal false true).toReal -
        (publicTest I f C n negate normal true true).toReal =
      orient negate ((NativeSenderOpening.test C (P I f) n ((R I f).valid n)).signedGap (P I f) n) /
        (publicCount I f n : ℝ) := by
  have nonzero : (publicCount I f n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  apply (eq_div_iff nonzero).2
  have mass (b : Bool) :
      (∑ k, (OriginalGap.ordinaryTest (C := C) (A I f) n (R I f) negate normal k b true).toReal) =
        (publicCount I f n : ℝ) * (publicTest I f C n negate normal b true).toReal :=
    PendingSelection.paddedTrial_mass false true (by decide) _
  rw [← OriginalGap.ordinary_sum (C := C) (A I f) n (R I f) negate normal,Finset.sum_sub_distrib,mass,mass]
  ring

/-- The original public-component experiment satisfies the corresponding
average of the component bounds, including the padding positions. -/
theorem public_bound :
    (publicTest I f C n negate normal false true).toReal -
        (publicTest I f C n negate normal true true).toReal ≤
      (∑ component, componentBound I f C n plan decode L negate positive dummy normal component (W := W)) /
        (publicCount I f n : ℝ) := by
  rw [public_gap I f C n negate normal]
  exact div_le_div_of_nonneg_right (total_bound I f C n plan decode L negate positive dummy normal (W := W))
    (Nat.cast_nonneg _)

end
end OwfCommit.OperationalBound
