import OwfCommit.Simulation.StateRecovery.Frames
import OwfCommit.Recording.TrialSubspace.Align

/-! Tracing out an arbitrary spectator commutes with every estimator branch, including the maximally mixed reset on the residual sector. -/
namespace OwfCommit.StateRecoverySpectator

open Matrix ClassicalInteraction InteractiveHashing CHVSetupBound
open ProverInstruments HeavySourceEstimate PhysicalReadout ExtractionBoundMass
open EstimateConcentrationPlanes EstimateConcentrationHistory EstimateConcentrationRestore
open SourceRootReadout SourceStopExecution
open private OwfCommit.CMSZCompletion.op_idle from OwfCommit.Recording.Estimates.CMSZCompletion
open scoped Classical
open TrialSubspace.Bank (up up_mul up_one Factors)
open StateRecoveryFrames (decode live cutoff)
open StateRecoveryChannel (blank)
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {d w m n : ℕ} (L : HeavyWorkspaceSender.Layout d w)

theorem reduce_scalar (c : ℂ) (σ : Operator L.dim) :
    L.reduce (c • σ) = c • L.reduce σ := by
  ext i j : 1
  simp only [HeavyWorkspaceSender.Layout.reduce,Matrix.smul_apply,Finset.smul_sum]

theorem reduce_zero : L.reduce 0 = 0 := by
  ext i j : 1
  simp [HeavyWorkspaceSender.Layout.reduce]

theorem reduce_unit : L.reduce 1 = (w : ℂ) • (1 : Operator d) := by
  ext i j : 1
  simp [HeavyWorkspaceSender.Layout.reduce,Matrix.one_apply,nsmul_eq_mul]

theorem reduce_blank (hw : 0 < w) : L.reduce (blank L.dim) = blank d := by
  have dim : L.dim = d * w := by simpa using Fintype.card_congr L.coordinates
  have nz : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [blank,reduce_scalar,reduce_unit,smul_smul,blank]
  congr 1
  rw [dim,Nat.cast_mul,mul_inv, mul_assoc,inv_mul_cancel₀ nz,mul_one]

theorem reduce_push (K : Operator d) (σ : Operator L.dim) :
    L.reduce (push (up L K) σ) = push K (L.reduce σ) :=
  L.reduce_conjugate L K σ

variable (F : Frame d (d*m)) (K : Frame L.dim (L.dim*n))
    (align : effect K = up L (effect F)) (hw : 0 < w)

include align

theorem transfer_up (b y c : Bool) : transfer K b y c = up L (transfer F b y c) := by
  cases b <;> cases y <;> cases c <;>
    simp [transfer,enter,leave,align,up_mul,up_one]

theorem after_reduce (t : ℕ) (b : Bool) (h : Bits (2*t)) (σ : Operator L.dim) :
    L.reduce (after K t b h σ) = after F t b h (L.reduce σ) := by
  induction t generalizing b σ with
  | zero => rfl
  | succ t ih => rw [after,after,ih,transfer_up L F K align,reduce_push]

include hw

theorem decode_reduce (b : Bool) (σ : Operator L.dim) :
    L.reduce ((decode K).apply (load K b σ)) = (decode F).apply (load F b (L.reduce σ)) := by
  cases b
  · have diff : 1 - effect K = up L (1 - effect F) := by rw [map_sub,up_one,align]
    rw [cutoff,cutoff,reduce_scalar,reduce_blank L hw,diff,align,← up_mul]
    exact congrArg (· • blank d) (RootCircuitDual.trace_extend L _ _)
  · rw [live,live]

theorem cleanup_reduce (t : ℕ) (b : Bool) (σ : Operator L.dim) :
    L.reduce ((decode K).apply (branchOperator (cleanup K.P K.Q t b) () (load K b σ))) =
      (decode F).apply (branchOperator (cleanup F.P F.Q t b) () (load F b (L.reduce σ))) := by
  induction t generalizing b σ with
  | zero =>
    rw [cleanup,cleanup,OwfCommit.CMSZCompletion.op_idle,OwfCommit.CMSZCompletion.op_idle]
    exact decode_reduce L F K align hw b σ
  | succ t ih =>
    cases b with
    | true =>
      rw [clean_live,clean_live,live,live]
    | false =>
      rw [clean_next,clean_next]
      simp only [discard_sum,L.reduce_sum,ih,transfer_up L F K align,reduce_push]

theorem fine_reduce (t : ℕ) (h : Bits (2*(t+1))) (σ : Operator L.dim) :
    L.reduce (branchOperator (fine K (decode K) t) h σ) =
      branchOperator (fine F (decode F) t) h (L.reduce σ) := by
  rw [fine,fine,surround_branch,surround_branch,work_load,work_load,
    cleanup_reduce L F K align hw,after_reduce L F K align]

omit align hw

variable (G : Dilation d) (H : Dilation L.dim)
    (equal : H.initᴴ * H.accept * H.init = up L (G.initᴴ * G.accept * G.init))

include equal

theorem frame_up : effect (physicalFrame H) = up L (effect (physicalFrame G)) := by
  change (Layout.J H)ᴴ * Layout.P H * Layout.J H =
    up L ((Layout.J G)ᴴ * Layout.P G * Layout.J G)
  rw [Layout.compression,Layout.compression,equal,map_add,map_smul,map_smul,up_one]

include hw in
theorem branch_reduce (t : ℕ) (x : Option (Fin (2*(t+1)+1))) (σ : Operator L.dim) :
    L.reduce (branchOperator (estimator H t) x σ) =
      branchOperator (estimator G t) x (L.reduce σ) := by
  simp only [estimator,EstimateConcentrationLaw.readout_op,L.reduce_sum]
  apply Finset.sum_congr rfl
  intro h _
  split
  · exact fine_reduce L (physicalFrame G) (physicalFrame H) (frame_up L G H equal) hw t h σ
  · exact reduce_zero L

theorem factors (t : ℕ) : Factors L (estimator G t) (estimator H t) := by
  intro A
  by_cases pos : 0 < w
  · apply RootCircuitDual.trace_ext
    intro σ
    have tr (B : Operator d) (ρ : Operator L.dim) :
        (up L B * ρ).trace = (B * L.reduce ρ).trace := RootCircuitDual.trace_extend L B ρ
    simp only [RootCircuitDual.trace_pull,tr,branch_reduce L pos G H equal]
  · ext i j : 1
    exact False.elim (pos (Nat.zero_lt_of_lt (L.coordinates i).2.isLt))

end

end OwfCommit.StateRecoverySpectator
