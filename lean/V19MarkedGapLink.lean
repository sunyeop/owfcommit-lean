import V19MarkedDecomposition
import V19MarkedNative

/-! Identify the decomposed native marked score with the two retained
opening sectors of the same physical row. -/
namespace OwfCommit.V19MarkedGapLink

open NativeSenderOpening V19PrivateStopping V19PublicKey CompilerTarget
open V19MarkedDecomposition V19MarkedMass TwoPhaseCommitment
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
variable (component : Fin ((A I f).componentsPred n+1)) (j : Fin ((A I f).repetitionsPred n+1))
private abbrev selected := componentCopies (A I f) n component j

private theorem raw_native {W : ℕ} (negate : Bool) (normal : (A I f).normal n = true)
    (u : V19MarkedNative.Draw I f C R n (W := W)) :
    ((drawTest (A I f) n R negate normal component u false) true).toReal -
      ((drawTest (A I f) n R negate normal component u true) true).toReal =
      V19MarkedNative.rawGap I f C R n (selected I f n component j) normal negate u := by
  rcases u with ⟨saved,tape,_ | p⟩
  · simp [drawTest,V19MarkedNative.rawGap]
  · let t := localTest C (R.protocol (A I f).copies.protocol) n p
    let restricted := R.restrictedTest n t
    let label := (A I f).copies.honestOpening.shareLabels restricted n
    let i := selected I f n component j
    have actual (b : Bool) : OpeningHybrid.probability (nativeTest (A I f) n R negate normal component p b) =
        OpeningHybrid.probability (OpeningHybrid.share restricted (A I f).copies.protocol n label negate
          (V19MarkedNative.shareIndex I f R n i normal t) b) := by
      unfold nativeTest
      simp only [OpeningHybrid.probability_share, restricted, R.challenge_restricted]
      congr 2
      apply Fin.ext
      change component.val = (((A I f).copies.pair n) (((A I f).copies.pair n).symm (component,j))).1.val
      rw [Equiv.apply_symm_apply]
    change OpeningHybrid.probability (nativeTest (A I f) n R negate normal component p false) -
        OpeningHybrid.probability (nativeTest (A I f) n R negate normal component p true) = _
    rw [actual false,actual true]
    rfl

variable (D : Recording C) {W : ℕ} [NeZero W]
  (readMemory : D.Memory → V19ScheduledRecorder.Lists F (A I f) n W)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

private abbrev choose := fun i t m s => V19ScheduledRecorder.choose I f n i t m (readMemory s)
private abbrev active := componentActive (A I f) n component

/-- The raw marked contribution in the whole-score decomposition is the
sum of the first- and second-branch retained scores on the same fair draw. -/
theorem rawMarkedGap_eq_retained (normal : (A I f).normal n = true) :
    let i := selected I f n component j
    let predicate := choose I f C n D readMemory
    let mask := active I f n component
    rawMarkedGap D (A I f) n R predicate negate normal component readMemory i =
      mean (V19MarkedDraw.fair D (A I f) n R predicate mask readMemory i)
        (V19MarkedDraw.index D (A I f) n R predicate mask readMemory i)
        (fun u => (V19RecordedCollision.sector I f C R n i negate u).1 +
          (V19RecordedSecond.measurement I f C R n i L negate positive u).gap) := by
  dsimp only
  unfold rawMarkedGap mean
  apply Finset.sum_congr rfl
  intro k _
  let e := V19MarkedDraw.index D (A I f) n R (choose I f C n D readMemory) (active I f n component) readMemory
    (selected I f n component j)
  have row := (V19MarkedNative.fair_scores I f C R n (selected I f n component j) L negate positive normal D
    readMemory (active I f n component) (e k).val (e k).property).1
  exact congrArg (fun x : ℝ => ProverResponseLaw.prefixWeight _ e k * x)
    ((raw_native I f C R n component j negate normal (e k).val).trans row)

end
end OwfCommit.V19MarkedGapLink
