import V19JobProofSchedule

/-! Native laws for the two source-job intervals. The physical suffix
starts immediately after the selected slot's last acknowledgment. -/
namespace OwfCommit.V19JobProofEndpoint

open ClassicalInteraction NativeSenderOpening NativeIHSource
open V19PublicKey (Index)
open V19UniformSender (memory)
open V19HeavyParentInstrument (Program jobs)
open V19ResponderProofLink (Relation Live)
open V19CampaignProofDraw (Mixtures)
open V19ProtectedMiss (sitesAt)
open V19SelectedSourceIH (copyStart jobClock)
open V19Parameters (output)
open V19SourceExtraction (pivots)
open V19JobProofSource (selected resumed)
open V19JobProof (liftPoint)
open V19CHVWireOracle (Coordinate completeProgram selectedOffset)
open V19OperationalPooledCHV (Native)
open V19MarkedDecomposition (componentCopies)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {n : ℕ} {normal : (V19Grid.schedule I.wire f).normal n = true}

local notation "S" => V19Grid.schedule I.wire f
local notation "m" => pivots n (d n)
local notation "w" => output n 0

section
variable (A : V19UniformSender.Program) (k : ℕ)
    {B : Circuit} {R : Relation B.memory (memory A n)} (g : B.Control → Message)
    (zero : R 0 0) (send : ∀ j t c, Live R R (fun z => (z.1,g z.2))
      (V19SendProofPlan.send A n k j t (g c)) 1 (Program.send (B.send j t c)))
    (mix : Mixtures R) (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (site : Fin (sitesAt I f n)) (q : Coordinate B) (cap : output n 0 + pivots n (d n) ≤ k)

local notation "work" => V19SelectedSourceIH.jobs I.wire f n normal i

include zero send mix cap

theorem pre_live :
    Live R R (liftPoint (C := B) g)
      (pre A I f n k i site (q.1,g q.2)) (preTicks I f n site)
      (jobs (C := B) (V19Abort.rule I.wire f) n ((work).take site.val)
        (copyStart I.wire f n i) (some q)) := by
  have H := V19JobProof.live A n k (V19Abort.rule I.wire f) (C := B) g zero send mix
    (copyStart I.wire f n i) m w _ (V19JobProofSource.prior I f n normal i site) (some q) cap
  rw [V19JobProofSource.before_length] at H
  exact H

theorem post_live :
    Live R R (liftPoint (C := B) g)
      (post A I f n k i site (q.1,g q.2)) (postTicks I f n site)
      (jobs (C := B) (V19Abort.rule I.wire f) n ((work).drop (site.val+1))
        (jobClock I.wire f n i ((work).take site.val) + 2*m) (some q)) := by
  have H := V19JobProof.live A n k (V19Abort.rule I.wire f) (C := B) g zero send mix
    (resumed I f n i site) m w _ (V19JobProofSource.later I f n normal i site) (some q) cap
  rw [V19JobProofSource.after_length] at H
  rw [V19JobProofSource.selected_eq]
  exact H
end

section
variable {sign : Bool} {accuracy b : ℕ}
    (X : Native I f n normal sign accuracy b)
    (c : Fin ((V19Grid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((V19Grid.schedule I.wire f).repetitionsPred n+1))
    {contexts : ℕ} (θ : Fin contexts)
    (p : Choice X.recorder.T (sitesAt I f n) X.recorder.padded)

local notation "i" => componentCopies S n c j
local notation "C₀" => X.recorder.circuit

theorem selected_offset :
    selectedOffset X c j p = selected I f n i p.site :=
  V19JobProofSource.selected_eq I f n normal i p.site

theorem complete_live (A : V19UniformSender.Program) (k : ℕ)
    {R : Relation X.recorder.circuit.memory (memory A n)}
    (g : X.recorder.circuit.Control → Message)
    (zero : R 0 0) (send : ∀ a t u, Live R R (fun z => (z.1,g z.2))
      (V19SendProofPlan.send A n k a t (g u)) 1 (Program.send ((C₀).send a t u)))
    (mix : Mixtures R) (q : Coordinate C₀) (cap : w+m ≤ k) :
    Live R R (liftPoint (C := C₀) g)
      (post A I f n k i p.site (q.1,g q.2)) (postTicks I f n p.site)
      (completeProgram X c j θ p q) :=
  post_live (I := I) (f := f) (n := n) (normal := normal) A k (B := C₀) g zero send mix
    i p.site q cap
end

end
end OwfCommit.V19JobProofEndpoint
