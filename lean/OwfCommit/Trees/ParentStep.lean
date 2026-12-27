import OwfCommit.Binding.ConditionalParent

/-! The candidate count on the actual row left by a completed native parent. -/
namespace OwfCommit.ParentStep

open InteractiveHashing NativeHonestTree NativeTape.Reader NativeSenderOpening PrivateStopping
open TreeCandidates CausalIH GuardedJobIH ReachedParentCount ParentCountingLaw
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.GuardedJobIH.drive_replay OwfCommit.GuardedJobIH.pivotOffset from OwfCommit.Binding.GuardedJobIH
open private OwfCommit.ReachedParentCount.expect_congr from OwfCommit.Recording.Roots.ReachedParentCount

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
  (i : Fin ((ProtocolGrid.schedule K f).copies.count n))
private abbrev rule := ExchangeGrammar.rule K f
variable (prior later : Jobs) (id : ℕ) (N : NodeSpec)

def wordsAt (saved : Transcript → D.Memory → ℕ → Finset Message) (tree : Shape)
    (path : List ℕ) (p : Row D) : Finset Message :=
  candidates ((ProtocolGrid.schedule K f).primitives n)
    (nodeWire (SourceCompletion.shape K f n normal i) (p.transcript.drop (i.val * (ProtocolGrid.schedule K f).copies.span n)))
    (allowed K f n normal i) (saved p.transcript p.memory) tree path

/-- Forgetting the decoded IH transcript recovers the native output law,
including the original probability of abort. -/
theorem project (partition : ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i prior) :
    (jobFromRow K f D n normal i prior N q).map (Option.map (fun x => x.2.2)) =
      freshRows D (rule K f) n N.challenges N.outputWidth 0 (jobClock K f n normal i prior) (some q) := by
  let j := jobClock K f n normal i prior
  let read := readJob D N.challenges N.outputWidth 0 j
  let run := freshRows D (rule K f) n N.challenges N.outputWidth 0 j (some q)
  have tag : (jobFromRow K f D n normal i prior N q).map (Option.map (fun x => x.2.2)) =
      (run.map read).map (Option.map Prod.snd) := by
    simp only [jobFromRow,afterJob,PMF.pure_bind,PMF.map_comp]
    apply congrArg (fun h => run.map h)
    funext x
    change ((read x).map ((q.transcript,q.memory),·)).map (fun a => a.2.2) = (read x).map Prod.snd
    cases read x <;> rfl
  rw [tag]
  change ((freshRows _ _ _ _ _ _ _ _).map (readJob _ _ _ _ _)).map _ = _
  rw [job_wire K f D n normal i prior later id N partition q atClock,PMF.map_comp,PMF.map_bind,
    ← freshRows_eq]
  apply congrArg (PMF.bind _)
  funext coins
  have exactDrive := OwfCommit.GuardedJobIH.drive_replay D (rule K f) n N.challenges N.outputWidth 0 j
    coins (wireState D q) q.memory atClock (fun a early answer t msg time legal => by
      rwa [← senderOK_at_parent K f n normal i prior later id N partition a early answer t msg time])
  refine Eq.trans ?_ exactDrive.symm
  apply congrArg (fun h => (wireReplay C ((rule K f).valid n) N.challenges N.outputWidth 0 j coins
    (wireState D q)).map h)
  funext x
  cases x <;> rfl

theorem mean_le (N' : NodeSpec) {arity : ℕ} (children : Fin arity → Shape) (path : List ℕ)
    (saved : Transcript → D.Memory → ℕ → Finset Message)
    (partition : ParentJobCoins.jobs K f n normal i = prior ++ (id,N) :: later)
    (atNode : AtPath (.parent id N N' arity children) (SourceCompletion.shape K f n normal i) path)
    (q : Row D) (atClock : q.transcript.length = jobClock K f n normal i prior)
    (stable : ∀ tail, saved (q.transcript ++ tail) q.memory = saved q.transcript q.memory) :
    expect (freshRows D (rule K f) n N.challenges N.outputWidth 0 (jobClock K f n normal i prior) (some q))
      (fun o => o.elim 0 (fun r => ((wordsAt K f D n normal i saved (.parent id N N' arity children) path r).card : ℝ≥0∞))) ≤
      24 + (2 : ℝ≥0∞)^(N.outputWidth+1) / 2^N.hashWidth *
        ((earlierTuples K f D n normal i children path saved (q.transcript,q.memory)).card : ℝ≥0∞) := by
  rw [← project K f D n normal i prior later id N partition q atClock,expect_map]
  apply le_trans (le_of_eq (OwfCommit.ReachedParentCount.expect_congr _ _
    (fun x => ((reachedWords K f D n normal i id N N' children path saved x).card : ℝ≥0∞)) ?_))
  swap
  · intro x live
    rcases x with _ | ⟨⟨t,mem⟩,τ,p⟩
    · simp [reachedWords]
    obtain ⟨rfl,rfl,history,memory⟩ := jobFromRow_history K f D n normal i prior later id N partition q atClock live
    change ((wordsAt K f D n normal i saved _ path p).card : ℝ≥0∞) = _
    unfold wordsAt reachedWords
    rw [show saved p.transcript p.memory = saved q.transcript q.memory by rw [history,memory,stable]]
    rfl
  · apply (ConditionalParent.mean_le K f D n normal i prior later id N N' children path saved partition atNode q atClock).trans
    rw [← mul_div_assoc, mul_div_right_comm]
    rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp

end
end OwfCommit.ParentStep
