import OwfCommit.Recording.ResponseSampler.Reach
import OwfCommit.Recording.ResponseSampler.Subset

/-! Every reported digest and successor control comes from an actual sender report, even when the recorder changes private memory. -/
namespace OwfCommit.ResponseSamplerReports

open ClassicalInteraction MeasuredProgramPlan ResponseSamplerLocal
open ResponseSamplerLink
open ResponseSamplerEmbed (route pull_route pull_constant)
open ProverInstruments NativeSenderOpening PrivateStopping
open HeavyParentInstrument EffectBound UniformCollision
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape Rest inject)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
open ResponseSamplerDriver (Driver Record Emitted Saved packet row saved emit before)
open BranchExecution FirstHitContinuation
open private OwfCommit.UniformCollision.replyTo OwfCommit.UniformCollision.routeStep
  OwfCommit.UniformCollision.arrivalRoute OwfCommit.UniformCollision.maskCode
  OwfCommit.UniformCollision.stepCode OwfCommit.UniformCollision.nativeStep from OwfCommit.Binding.Reduction.UniformCollision
open HeavyPrefixWorkspace (tree fixed successors)
open CommonPhysicalRoot (masks)
open ResponseSamplerReach (Ready)
open ResponseSamplerSubset (Tracks)
open ResponseSamplerRoute (select)
set_option maxRecDepth 2600

variable {C : Circuit} {M : Type} {d k : ℕ}
    {P : Driver C M d k} {D : Recording C} {project : D.Memory → M}
    {A : Schedule} {n : ℕ} {R : PublicStop.Rule} {N j : ℕ}
    (H : Ready P D project A n R N) (hj : j < N)


def Report (C : Circuit) (j : ℕ) (t : Transcript) (c : C.Control) (e : Message × C.Control) :=
  ∃ i, (C.send j t c).report i = some e

def Carries (D : Recording C) (j : ℕ) (x : RowLabel D) (e : Packet D) :=
  Report C j x.transcript x.control (e.digest,e.control)

def Here (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (z : Tape A n)
    (j : ℕ) (x : RowLabel D) : Prop :=
  (x.transcript,x.control) ∈ fixed C A n R z j

theorem observed (x : RowLabel D) (hx : (x.transcript,x.control) ∈ tree C A n R j)
    {e : Packet D} (seen : Carries D j x e) :
    (x.transcript,e.digest,e.control) ∈ masks C A n R j := by
  obtain ⟨i,hi⟩ := seen
  refine Finset.mem_biUnion.mpr ⟨(x.transcript,x.control),hx,?_⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp [hi]⟩

theorem exists_tape {z : Tape A n} {x : RowLabel D} (hx : Here D A n R z j x) :
    (x.transcript,x.control) ∈ tree C A n R j :=
  Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hx⟩

include H hj

theorem send (t : Transcript) (c : C.Control) :
    Tracks (H.rel (j+1)) (H.rel (j+1)) id (Report C j t c) (P.send j t c) P.sendTime
      (Program.send (C.send j t c)) := by
  intro L B hl hb linked
  let valid := fun o => ∃ i, (C.send j t c).report i = o
  let l := fun o => if valid o then L o else 0
  let b := fun o => if valid o then B o else 0
  have eqL : pull (Program.send (C.send j t c)) L =
      pull (Program.send (C.send j t c)) l := by
    unfold pull
    apply Finset.sum_congr rfl
    intro i _
    have yes : valid ((Program.send (C.send j t c)).report i) := ⟨i,rfl⟩
    simp only [l,ite_eq_left yes]
  have eqB : eval (P.send j t c) P.sendTime [] B = eval (P.send j t c) P.sendTime [] b := by
    apply ResponseSamplerSubset.eval_eq
    intro h len
    cases eq : (P.send j t c).output h with
    | none => simp [b,hb]
    | some e =>
      have yes : valid (some e) := H.reported j hj t c h e len eq
      exact (ite_eq_left yes).symm
  rw [eqL,eqB]
  apply H.send j hj t c l b (by simp [l,hl]) (by simp [b,hb])
  intro e
  by_cases yes : valid (some e)
  · simp only [l,b,id_eq,ite_eq_left yes]
    exact linked e yes
  · simp only [l,b,id_eq,ite_eq_right yes]
    exact H.zero _

theorem before_live (x : RowLabel D) (hx : (x.transcript,x.control) ∈ tree C A n R j) :
    Tracks (H.rel j) (H.rel (j+1)) (packet D project) (Carries D j x)
      (before P j (row D project x)) (P.captureTime + P.sendTime) (emitBeforeCode D j x) := by
  unfold before emitBeforeCode
  apply (ResponseSamplerSubset.all (H.capture j hj x.transcript x.control x.memory hx)).bind
  · rfl
  · rfl
  rintro ⟨_,m⟩ _
  apply ResponseSamplerSubset.routed
  refine (send H hj x.transcript x.control).change (g := packet D project) (H.zero _)
    (Option.map fun (m',c) => ⟨m',c,m⟩) (Option.map fun y => (y.1,y.2,project m))
    rfl rfl (by rintro ⟨_,_⟩; rfl) ?_
  rintro ⟨d,c⟩ e _ eq
  cases eq
  exact e

theorem emit_live (x : RowLabel D) (hx : (x.transcript,x.control) ∈ tree C A n R j) :
    Tracks (H.rel j) (H.rel (j+1)) (packet D project) (Carries D j x)
      (emit P j (row D project x)) P.block (emitCode D j x) := by
  unfold ResponseSamplerDriver.emit emitCode Driver.block
  rw [H.installed]
  apply (before_live H hj x hx).bind
  · rfl
  · rfl
  intro e seen
  apply ResponseSamplerSubset.routed
  have a := H.after j hj x.transcript e.digest e.control e.memory (observed x hx seen)
  refine (ResponseSamplerSubset.all a).change (g := packet D project) (H.zero _)
    (Option.map fun (_,mem) => ⟨e.digest,e.control,mem⟩) (Option.map fun m => (e.digest,e.control,m))
    rfl rfl (by rintro ⟨_,_⟩; rfl) ?_
  rintro ⟨_,_⟩ _ _ eq
  cases eq
  exact seen


end
end OwfCommit.ResponseSamplerReports
