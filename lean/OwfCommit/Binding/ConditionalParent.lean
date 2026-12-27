import OwfCommit.Recording.Roots.ReachedParentCount

/-! From a fixed parent-entry row, the native mean counts candidates in
the measured job wire and fixes the child lists before any parent row. -/
namespace OwfCommit.ConditionalParent

open NativeTape.Reader NativeHonestTree NativeSenderOpening PrivateStopping
open CausalIH GuardedJobIH ReachedParentCount
open scoped Classical ENNReal

open private OwfCommit.ReachedParentCount.expect_congr from OwfCommit.Recording.Roots.ReachedParentCount

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))
  (prior later : Jobs) (id : ℕ) (N N' : NodeSpec) {arity : ℕ} (children : Fin arity → Shape)
  (path : List ℕ) (saved : Transcript → D.Memory → ℕ → Finset Message)

/-- The same bound holds at every supplied sender posterior with the
correct scheduled clock. The original abort probability scores zero. -/
theorem mean_le
    (partition : ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)
    (atNode : AtPath (.parent id N N' arity children) (SourceCompletion.shape K f n normal i) path)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i prior) :
    expect (jobFromRow K f D n normal i prior N q)
      (fun x => ((reachedWords K f D n normal i id N N' children path saved x).card : ℝ≥0∞)) ≤
    ENNReal.ofReal (24 + (2 : ℝ)^(N.outputWidth+1) *
      (((earlierTuples K f D n normal i children path saved (q.transcript,q.memory)).card : ℝ) / (2 : ℝ)^N.hashWidth)) := by
  let h := (q.transcript,q.memory)
  let Γ := earlierLabels K f D n normal i N children path saved
  have compare (x) (live : x ∈ (jobFromRow K f D n normal i prior N q).support) :
      ((reachedWords K f D n normal i id N N' children path saved x).card : ℝ≥0∞) =
        prefixScore (fun r => meanReward (Γ r)) x := by
    rcases x with _ | ⟨⟨t,mem⟩,τ,p⟩
    · simp [reachedWords,prefixScore]
    obtain ⟨rfl,_,history,_⟩ := jobFromRow_history K f D n normal i prior later id N partition q atClock live
    exact compatible_of_history K f D n normal i prior later id N partition N' children path saved atNode atClock history
  rw [OwfCommit.ReachedParentCount.expect_congr _ _ (prefixScore fun r => meanReward (Γ r)) compare]
  have clock_on_support : ∀ r s, some (r,s) ∈ (PMF.pure (some (h,q))).support →
      s.transcript.length = jobClock K f n normal i prior := by
    intro r s seen
    have eq : some (r,s) = some (h,q) := by simpa using seen
    cases eq
    exact atClock
  have bound := (hnorv_bounds K f D n normal i prior later id N partition (PMF.pure (some (h,q)))
    clock_on_support Γ 52 (TriangularTwo.fixedSet N.challenges N.outputWidth)).1
  rw [expect_pure] at bound
  exact bound.trans (earlierLabelMean_le K f D n normal i N children path saved h)

end
end OwfCommit.ConditionalParent
