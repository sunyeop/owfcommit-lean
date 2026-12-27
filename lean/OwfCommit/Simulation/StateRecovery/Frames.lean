import OwfCommit.Simulation.StateRecovery.Channel
import OwfCommit.Recording.Concentration.Law
import OwfCommit.Recording.RootCircuit.Dual

/-! Invariance of the full estimator operation under replacement of the dilation. The two-plane calculation keeps the unnormalized posterior on every report, including cleanup exhaustion. -/
namespace OwfCommit.StateRecoveryFrames

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationPlanes EstimateConcentrationHistory EstimateConcentrationRestore
open SourceRootReadout SourceStopExecution
open private OwfCommit.CMSZCompletion.op_idle from OwfCommit.Recording.Estimates.CMSZCompletion
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d m n : ℕ} (F : Frame d (d*m)) (K : Frame d (d*n)) (same : effect F = effect K)

def decode := StateRecoveryChannel.channel F.J F.iso

theorem live (σ : Operator d) : (decode F).apply (load F true σ) = σ :=
  StateRecoveryChannel.on_input F.J F.iso σ

theorem cutoff (σ : Operator d) : (decode F).apply (load F false σ) =
    (effect F * (1 - effect F) * σ).trace • StateRecoveryChannel.blank d := by
  change (decode F).apply (residual F * σ * (residual F)ᴴ) = _
  rw [decode,StateRecoveryChannel.apply,← Matrix.mul_assoc,← Matrix.mul_assoc,
    init_residual,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul,Matrix.trace_zero,sub_zero,
    zero_add,Matrix.trace_mul_cycle,gram_residual]

include same

theorem transfer_eq (b y c : Bool) : transfer F b y c = transfer K b y c := by
  simp only [transfer,enter,leave,same]

theorem after_eq (t : ℕ) (b : Bool) (h : Bits (2*t)) (σ : Operator d) :
    after F t b h σ = after K t b h σ := by
  induction t generalizing b σ with
  | zero => rfl
  | succ t ih => rw [after,after,transfer_eq F K same,ih]

theorem decode_eq (b : Bool) (σ : Operator d) :
    (decode F).apply (load F b σ) = (decode K).apply (load K b σ) := by
  cases b
  · rw [cutoff,cutoff,same]
  · rw [live,live]

theorem cleanup_eq (t : ℕ) (b : Bool) (σ : Operator d) :
    (decode F).apply (branchOperator (cleanup F.P F.Q t b) () (load F b σ)) =
      (decode K).apply (branchOperator (cleanup K.P K.Q t b) () (load K b σ)) := by
  induction t generalizing b σ with
  | zero =>
    rw [cleanup,cleanup,OwfCommit.CMSZCompletion.op_idle,OwfCommit.CMSZCompletion.op_idle]
    exact decode_eq F K same b σ
  | succ t ih =>
    cases b with
    | true =>
      rw [clean_live,clean_live,live,live]
    | false =>
      rw [clean_next,clean_next]
      simp only [discard_sum,transfer_eq F K same,ih]

theorem fine_eq (t : ℕ) (h : Bits (2*(t+1))) (σ : Operator d) :
    branchOperator (fine F (decode F) t) h σ = branchOperator (fine K (decode K) t) h σ := by
  rw [fine,fine,surround_branch,surround_branch,work_load,work_load,
    after_eq F K same,cleanup_eq F K same]

omit same

variable (G H : Dilation d) (equal : G.initᴴ * G.accept * G.init = H.initᴴ * H.accept * H.init)

include equal

theorem frame_eq : effect (physicalFrame G) = effect (physicalFrame H) := by
  change (Layout.J G)ᴴ * Layout.P G * Layout.J G = (Layout.J H)ᴴ * Layout.P H * Layout.J H
  rw [Layout.compression,Layout.compression,equal]

theorem branch (t : ℕ) (x : Option (Fin (2*(t+1)+1))) (σ : Operator d) :
    branchOperator (estimator G t) x σ = branchOperator (estimator H t) x σ := by
  simp only [estimator,EstimateConcentrationLaw.readout_op]
  apply Finset.sum_congr rfl
  intro h _
  split
  · exact fine_eq (physicalFrame G) (physicalFrame H) (frame_eq G H equal) t h σ
  · rfl

theorem pull (t : ℕ) :
    ∀ E, RepairOperation.ipull (estimator G t) E = RepairOperation.ipull (estimator H t) E := by
  intro E
  apply RootCircuitDual.trace_ext
  intro σ
  simp only [RootCircuitDual.trace_pull,branch G H equal]

end

end OwfCommit.StateRecoveryFrames
