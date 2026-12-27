import OwfCommit.Recording.ResponseSampler.Reports

/-! Every surviving prefix is reachable on all receiver tapes agreeing up to its last completed round. -/
namespace OwfCommit.ResponseSamplerTree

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
open ResponseSamplerReports (Here Carries Report)
open PreKeyExecution (boundary)
open ResponseSamplerRoute (select Select)
set_option maxRecDepth 2300


variable {C : Circuit} {A : Schedule} {n j : ℕ} {R : PublicStop.Rule}
    {D : Recording C} {z : Tape A n}

def Agrees (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (j : ℕ) (z w : Tape A n) :=
  ∀ t : Transcript, t.length < j → ∀ m : Message, wire A n R z t m = wire A n R w t m

def Prefix (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (z : Tape A n)
    (j : ℕ) (x : RowLabel D) :=
  x.transcript.length = j ∧ ∀ w, Agrees A n R j z w → Here D A n R w j x

def SavedAt (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (z : Tape A n)
    (j : ℕ) (m : SavedLabel D) :=
  ∃ x : RowLabel D, Prefix D A n R z j x ∧ m.transcript = x.transcript ∧ Carries D j x m.packet

theorem Prefix.here {x : RowLabel D} (h : Prefix D A n R z j x) : Here D A n R z j x :=
  h.2 z (fun _ _ _ => rfl)

theorem first (z : Tape A n) : Prefix D A n R z 0 ⟨[],C.control,D.initial⟩ := by
  refine ⟨rfl,fun w _ => ?_⟩
  exact Finset.mem_singleton_self _

variable {x y : RowLabel D} {e : Packet D}

theorem next_row (seen : Carries D j x e)
    (here : Here D A n R z j x)
    (ok : OwfCommit.UniformCollision.replyTo D A n R z x.transcript e = some y) :
    Here D A n R z (j+1) y := by
  unfold OwfCommit.UniformCollision.replyTo at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    cases ok
    obtain ⟨i,hi⟩ := seen
    refine Finset.mem_biUnion.mpr ⟨(x.transcript,x.control),here,?_⟩
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
    simp only [hi,valid,ite_eq_left,Finset.mem_singleton]
  · contradiction

theorem advance (hx : Prefix D A n R z j x) (seen : Carries D j x e)
    (ok : OwfCommit.UniformCollision.replyTo D A n R z x.transcript e = some y) :
    Prefix D A n R z (j+1) y := by
  constructor
  · unfold OwfCommit.UniformCollision.replyTo at ok
    dsimp only at ok
    split at ok
    · cases ok
      simp [hx.1]
    · contradiction
  · intro w same
    apply next_row seen (hx.2 w fun t len => same t (Nat.lt_succ_of_lt len))
    unfold OwfCommit.UniformCollision.replyTo at ok ⊢
    rw [← same x.transcript (by rw [hx.1]; omega) e.digest]
    exact ok

theorem route {choose : Predicate D A n} {active : Active A n}
    (hx : Prefix D A n R z j x) (seen : Carries D j x e)
    (ok : OwfCommit.UniformCollision.routeStep D A n R choose active z j x (some e) = some y) :
    Prefix D A n R z (j+1) y := by
  rw [OwfCommit.UniformCollision.routeStep] at ok
  split at ok
  · exact advance hx seen ok
  · have select {T : Type} {v : Option T} {w : T} {b : Prop} [Decidable b]
        (e : (if b then v else none) = some w) : v = some w := by
      split at e
      · exact e
      · contradiction
    exact advance hx seen (select ok)

theorem after_key (normal : A.normal n = true) (i : Fin (A.copies.count n))
    (key : Bits (A.setup n).keyWidth) (u : Rest A n i) (m : SavedLabel D)
    (hx : SavedAt D A n R (inject A n i (fun _ => false) u) (boundary A n i) m)
    (ok : OwfCommit.UniformCollision.replyTo D A n R (inject A n i key u)
      m.transcript m.packet = some y) :
    Here D A n R (inject A n i key u) (answerAt A n i) y := by
  obtain ⟨p,hp,eq,seen⟩ := hx
  rw [eq] at ok
  apply next_row seen _ ok
  apply hp.2
  intro t len v
  exact PreKeyExecution.reply_before A n i R normal (fun _ => false) key u t len v


end
end OwfCommit.ResponseSamplerTree
