import OwfCommit.Recording.Construction.Earlier
import OwfCommit.Recording.ResponseSampler.Travel

/-! After running the ordinary recorder on an earlier copy the experiment retains only the current public history and sender control. -/
namespace OwfCommit.RecorderConstructionFixed

open ClassicalInteraction Matrix
open HeavyParentInstrument (Program)
open MeasuredProgramPlan (Plan Bounded eval)
open ResponseSamplerLocal (bind constant eval_bind eval_constant)
open ResponseSamplerLink (Relation Live Final)
open ResponseSamplerEmbed (Realizes Reads pull_constant route pull_route)
open EffectBound (pull pull_continueWith)
open scoped Classical
open PrivateStopping (Recording Active)
open NativeSenderOpening (Circuit)
open TwoPhaseCommitment (Schedule)
open KeyInjection (Tape)
open ResponseSamplerDriver (Driver Record)
open ResponseSamplerReach (Ready)
open ResponseSamplerSequence (earlierSteps)
open ResponseSamplerRoute (Select select)
open CHVSourceInput (RowData fixed)
open RecorderConstructionEarlier (earlier row)
open ResponseSamplerLocal (eval_map)
open RecorderConstructionDraw (Fair Mixtures Draw pull_draw)
open UniformCollision (fairBits)
open CHVWireOracle (Coordinate)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {C : Circuit} {M : Type} {D k : ℕ}
    (P : Driver C M D k) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
    (choose : Select A n M) (active : Active A n) (tape : Tape A n)
    (B : Recording C) (project : B.Memory → M)

def point (q : Record C M) : Coordinate C := (q.1,q.2.1)
def visible (q : RowData B) : Coordinate C := (q.1,q.2.1)

def prepare (j : ℕ) :=
  ResponseSamplerLocal.map (earlierSteps P A n R choose active tape (project B.initial) j)
    (Option.map (point (C := C)))

def written (j : ℕ) :=
  route (fixed B A n R (select A n choose B project) tape active j) (Option.map (visible B))

theorem live {N : ℕ} (h : Ready P B project A n R N) (j : ℕ) (hj : j ≤ N) :
    Live (h.rel 0) (h.rel j) id (prepare P A n R choose active tape B project j)
      (j*P.block) (written A n R choose active tape B project j) := by
  intro E F a b link
  have law := (ResponseSamplerTravel.prefix_live P A n R choose active tape B project h j hj).forget
  rw [prepare,eval_map,written,pull_route,earlier]
  exact law _ _ a b fun p => link (p.transcript,p.control)

theorem random {d w : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] (e : Bits w ≃ Y)
    {S : Relation d D} (mix : Mixtures S) {Q : Plan (Bits w) D k} (coin : Fair Q) :
    Draw S (ResponseSamplerLocal.map Q e) 1
      (Program.draw (PMF.uniformOfFintype Y) d) := by
  intro E F h
  rw [eval_map,coin,pull_draw,← Equiv.sum_comp e]
  simp only [PMF.uniformOfFintype_apply,← Fintype.card_congr e]
  simpa only [PMF.uniformOfFintype_apply,Function.comp_apply] using
    mix (PMF.uniformOfFintype (Bits w)) (E ∘ e) (F ∘ e) fun i => h (e i)

end

end OwfCommit.RecorderConstructionFixed
