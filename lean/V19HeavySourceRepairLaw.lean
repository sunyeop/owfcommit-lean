import V19SourceGuessEffect
import V19SourceCapture
import SourceRepairCost
import V19HeavyCapturedCut

/-! The signed source loss uses the original stopped capture. CMSZ enters
through its estimate calibration and the error events of actual repeat
estimates on the recorded branches. -/
namespace OwfCommit.V19HeavySourceRepairLaw

open ClassicalInteraction ProverInstruments SourceStopExecution.Recorder
open SourceRepairCost
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19SourceCapture.prefix_eq_checkpoint from V19SourceCapture
open private OwfCommit.SourceRepairCost.expectation_success from SourceRepairCost

private abbrev prob := CompilerTarget.probability

section Physical

open SourceStopExecution

section EstimateComparison

variable {L : Type} [Fintype L]

private theorem expectation_sub {A : Type} [Fintype A] (μ : PMF A) (f g : A → ℝ) :
    expectation μ (fun a => f a - g a) = expectation μ f - expectation μ g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

/-- Both estimates are drawn from the same joint law, including failures.
The score loss is charged to the tail probability of their discrepancy. -/
theorem estimateDifference_le (μ : PMF (L × L)) (value : L → ℝ)
    (range : ∀ a, value a ∈ Set.Icc (-(1/2) : ℝ) (3/2))
    {threshold tail : ℝ} (threshold_nonneg : 0 ≤ threshold)
    (bound : eventProb μ (fun a => threshold < |value a.1 - value a.2|) ≤ tail) :
    expectation (μ.map Prod.fst) value - expectation (μ.map Prod.snd) value ≤
      threshold + 2*tail := by
  let large := fun a : L × L => threshold < |value a.1 - value a.2|
  have pointwise (a : L × L) :
      value a.1 - value a.2 ≤ threshold + 2 * (if large a then 1 else 0) := by
    by_cases bad : large a
    · rw [ite_eq_left bad]
      linarith only [(range a.1).2,(range a.2).1,threshold_nonneg]
    · rw [ite_eq_right bad, mul_zero, add_zero]
      exact (le_abs_self _).trans (le_of_not_gt bad)
  rw [expectation_map, expectation_map, ← expectation_sub]
  calc
    _ ≤ expectation μ (fun a => threshold + 2 * (if large a then 1 else 0)) := by
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (pointwise a) ENNReal.toReal_nonneg
    _ = expectation μ (fun _ => threshold) + 2 * eventProb μ large := by
      simp only [expectation, eventProb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      by_cases yes : large a <;> simp [yes, mul_comm]
    _ = threshold + 2 * eventProb μ large :=
      congrArg (fun t => t + 2 * eventProb μ large) (expectation_const μ threshold)
    _ ≤ threshold + 2*tail := add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left bound (show (0 : ℝ) ≤ 2 by norm_num))

end EstimateComparison

section EstimateReplay

@[local simp] private theorem map_const_fun {A B : Type} (μ : PMF A) (b : B) :
    μ.map (fun _ => b) = PMF.pure b := PMF.map_const _ _

@[local simp] private theorem map_identity_fun {A : Type} (μ : PMF A) :
    μ.map (fun a => a) = μ := PMF.map_id _

@[local simp] private theorem bind_const_fun {A B : Type} (μ : PMF A) (ν : PMF B) :
    μ.bind (fun _ => ν) = ν := PMF.bind_const _ _

variable {sites padded d estimates seeds indices fingerprints : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)

abbrev Label (estimates : ℕ) := Option (Fin estimates)

def first (s : Memory d) : PMF (Label estimates) :=
  if s.alive then Quantum.law R.estimate s.state else PMF.pure none

def postEstimate (s : Memory d) (e : Label estimates) : Memory d :=
  match e with
  | none => ⟨false,s.state⟩
  | some e => ⟨true,Quantum.posterior R.estimate s.state (some e)⟩

theorem stopEstimate_eq_map (s : Memory d) :
    R.stopEstimate s = (first R s).map
      (fun e => e.map fun i => (i,(postEstimate R s (some i)).state)) := by
  cases h : s.alive <;> simp [Operations.stopEstimate,first,h,postEstimate,PMF.pure_map]

def terminalPair (s : Memory d) : PMF (Label estimates × Label estimates) :=
  (first R s).bind fun e => (first R (postEstimate R s e)).map (e, ·)

theorem terminalPair_eq_stopEstimate (s : Memory d) :
    terminalPair R s = (R.stopEstimate s).bind fun o =>
      (first R (o.elim ⟨false,s.state⟩ (fun p => ⟨true,p.2⟩))).map (o.map Prod.fst, ·) := by
  rw [stopEstimate_eq_map, PMF.bind_map]
  unfold terminalPair
  congr 1
  funext e
  cases e <;> rfl

theorem terminalPair_first (s : Memory d) :
    (terminalPair R s).map Prod.fst = first R s := by
  simp [terminalPair,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_pure]

theorem terminalPair_second (s : Memory d) :
    (terminalPair R s).map Prod.snd = (first R s).bind (fun e => first R (postEstimate R s e)) := by
  simp [terminalPair,PMF.map_bind,PMF.map_comp,Function.comp_def]

variable [Nonempty (Fin seeds)]

def repairedPair (s : Memory d) (c : Fin padded) : PMF (Label estimates × Label estimates) :=
  (R.draw s c).bind fun o => (first R (R.advance s c o)).map (o.map Prod.fst, ·)

theorem draw_first (s : Memory d) (c : Fin padded) :
    (R.draw s c).map (Option.map Prod.fst) = first R s := by
  cases h : s.alive with
  | false => simp [Operations.draw,first,h,PMF.pure_map]
  | true =>
    simp only [Operations.draw,first,h,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,PMF.map_bind]
    conv_rhs => rw [← PMF.bind_pure (Quantum.law R.estimate s.state)]
    congr 1
    funext e
    cases e <;> simp [PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.pure_map]

theorem repairedPair_first (s : Memory d) (c : Fin padded) :
    (repairedPair R s c).map Prod.fst = first R s := by
  rw [← draw_first R s c]
  rw [repairedPair,PMF.map_bind]
  change ((R.draw s c).bind fun o =>
    ((first R (R.advance s c o)).map (o.map Prod.fst, ·)).map Prod.fst) =
      (R.draw s c).bind (fun o => PMF.pure (o.map Prod.fst))
  simp [PMF.map_comp,Function.comp_def]

theorem repairedPair_second (s : Memory d) (c : Fin padded) :
    (repairedPair R s c).map Prod.snd =
      (R.draw s c).bind (fun o => first R (R.advance s c o)) := by
  simp [repairedPair,PMF.map_bind,PMF.map_comp,Function.comp_def]

end EstimateReplay

section Stopped

variable {sites padded d estimates seeds indices fingerprints T : ℕ} {Image : Type}
  (R : Operations sites padded d estimates seeds indices fingerprints Image)
  [Nonempty (Fin seeds)]

/-- Score an abort by the same fair guess as the signed native comparison. -/
def fairScore (test : State d → PMF Bool) (s : Memory d) : PMF Bool :=
  if s.alive then test s.state else PMF.uniformOfFintype Bool

def terminalScore (test : State d → PMF Bool) : Option (Fin estimates × State d) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some (_,ρ) => test ρ

/-- Run the original source capture and test only its returned state with
the unrecorded continuation. -/
def capturedScore [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d) (test : State d → PMF Bool) :
    PMF Bool :=
  (V19SourceCapture.measure (T := T) R s).bind (fun p => terminalScore test p.terminal)

private theorem capture_eq_sampled [Nonempty (Fin T)] [Nonempty (Fin padded)]
    (s : Memory d) (test : State d → PMF Bool) :
    capturedScore (T := T) R s test =
      ((R.kernel.logged.withFreshStop (s,[]) (fun p =>
        (R.stopEstimate p.1).bind (terminalScore test)) : PMF (Fin T × Bool)).map Prod.snd) := by
  have idMap (μ : PMF Bool) : μ.map (fun b => b) = μ := PMF.map_id _
  simp only [capturedScore,V19SourceCapture.measure,V19SourceCapture.atStop,
    OwfCommit.V19SourceCapture.prefix_eq_checkpoint,Kernel.withFreshStop,PMF.map_bind,
    PMF.map_comp,Function.comp_def,PMF.bind_bind,PMF.bind_map,idMap]

private theorem capture_loss [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d)
    (test : State d → PMF Bool) {cycleCost estimateCost : ℝ} (cycle_nonneg : 0 ≤ cycleCost)
    (cycle : ∀ p c, prob (fairScore test p) - nextScore R.kernel
      (fun q => prob (fairScore test q)) p c ≤ cycleCost)
    (last : ∀ p, prob (fairScore test p) -
      prob ((R.stopEstimate p).bind (terminalScore test)) ≤ estimateCost) :
    prob (fairScore test s) - prob (capturedScore (T := T) R s test) ≤
      ((T-1 : ℕ) : ℝ) * cycleCost + estimateCost := by
  let K := R.kernel.logged
  let pre := fun p : Memory d × V19SourceCapture.Records padded estimates seeds indices fingerprints =>
    prob (fairScore test p.1)
  let probe := fun p : Memory d × V19SourceCapture.Records padded estimates seeds indices fingerprints =>
    (R.stopEstimate p.1).bind (terminalScore test)
  have post : preStopScore K (s,[]) (fun p => prob (probe p)) T =
      prob (capturedScore (T := T) R s test) := by
    rw [capture_eq_sampled (T := T) R s test]
    exact preStopScore_eq_sampled K (s,[]) probe T
  have hT : 0 < T := Fin.pos_iff_nonempty.mpr inferInstance
  have hP : 0 < padded := Fin.pos_iff_nonempty.mpr inferInstance
  have preLoss := preStop_loss K (s,[]) pre hT hP cycle_nonneg
    (fun j hj x _ => cycle (K.before (s,[]) x.1 x.2 ⟨j,by omega⟩).1 (x.1 ⟨j,by omega⟩))
  have terminalLoss : preStopScore K (s,[]) pre T -
      preStopScore K (s,[]) (fun p => prob (probe p)) T ≤ estimateCost := by
    let start : Memory d × V19SourceCapture.Records padded estimates seeds indices fingerprints := (s,[])
    have atSlot (j : Fin T) : slotScore K start pre j -
        slotScore K start (fun p => prob (probe p)) j ≤ estimateCost := by
      unfold slotScore
      rw [← Finset.sum_sub_distrib, ← one_mul estimateCost, ← K.pathWeight_sum start hP, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (last (K.before start x.1 x.2 j).1) (K.pathWeight_nonneg start x)
    rw [preStopScore,preStopScore,← sub_div,← Finset.sum_sub_distrib]
    apply (div_le_iff₀ (by exact_mod_cast hT : (0 : ℝ) < T)).mpr
    calc
      _ ≤ ∑ _j : Fin T, estimateCost := Finset.sum_le_sum fun j _ => atSlot j
      _ = estimateCost * (T : ℝ) := by simp [mul_comm]
  rw [post] at terminalLoss
  change prob (fairScore test s) - _ ≤ _ at preLoss
  linarith only [preLoss,terminalLoss]

/-- Primitive guarantees for the value estimator used inside this very
recorder. The two error probabilities are read on the actual first and
fresh estimate labels. -/
structure EstimatorBounds (test : State d → PMF Bool) (η δ repairError : ℝ) where
  value : Option (Fin estimates) → ℝ
  range : ∀ a, value a ∈ Set.Icc (-(1/2) : ℝ) (3/2)
  tolerance_nonneg : 0 ≤ η
  repairError_nonneg : 0 ≤ repairError
  unbiased : ∀ p, expectation (first R p) value = prob (fairScore test p)
  repeat_estimate : ∀ p, eventProb (terminalPair R p)
    (fun a => η < |value a.1 - value a.2|) ≤ δ
  after_repair : ∀ p c, eventProb (repairedPair R p c)
    (fun a => 2*η < |value a.1 - value a.2|) ≤ repairError

omit [Nonempty (Fin seeds)] in
private theorem terminalScore_expectation (s : Memory d) (test : State d → PMF Bool) :
    prob ((R.stopEstimate s).bind (terminalScore test)) =
      expectation (first R s) (fun e => prob (fairScore test (postEstimate R s e))) := by
  rw [stopEstimate_eq_map,PMF.bind_map]
  change (((first R s).bind _) true).toReal = _
  rw [← OwfCommit.SourceRepairCost.expectation_success,expectation_bind]
  simp only [OwfCommit.SourceRepairCost.expectation_success, Function.comp_def]
  apply Finset.sum_congr rfl
  intro a _
  cases a <;> rfl

/-- The actual stopped source capture loses at most the scheduled sum of
the CMSZ charges, including its final estimate. -/
theorem capture_le [Nonempty (Fin T)] [Nonempty (Fin padded)] (s : Memory d)
    (test : State d → PMF Bool) {η δ repairError : ℝ}
    (E : EstimatorBounds R test η δ repairError) :
    prob (fairScore test s) - prob (capturedScore (T := T) R s test) ≤
      ((T-1 : ℕ) : ℝ) * (2*η+2*repairError) + (η+2*δ) := by
  apply capture_loss R s test (by linarith only [E.tolerance_nonneg,E.repairError_nonneg])
  · intro p c
    have step := estimateDifference_le (repairedPair R p c) E.value E.range
      (show 0 ≤ 2*η by linarith only [E.tolerance_nonneg]) (E.after_repair p c)
    rw [repairedPair_first, repairedPair_second, expectation_bind, E.unbiased] at step
    simp_rw [E.unbiased] at step
    exact step
  · intro p
    rw [terminalScore_expectation]
    have step := estimateDifference_le (terminalPair R p) E.value E.range
      E.tolerance_nonneg (E.repeat_estimate p)
    rw [terminalPair_first,terminalPair_second,expectation_bind,E.unbiased] at step
    simp_rw [E.unbiased] at step
    exact step

end Stopped
end Physical

namespace NativeClock

open NativeSenderOpening PrefixExecution ProverInstruments TwoPhaseCommitment CompilerTarget
open V19KeyInjection V19PrivateStopping V19RecordingTransfer V19OrderedTransfer
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19RecordingTransfer.ordinary OwfCommit.V19RecordingTransfer.tail from V19RecordingTransfer
open private OwfCommit.V19OrderedTransfer.finish from V19OrderedTransfer

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (tape : Tape A n) (horizon tick : ℕ)
  (test : Bool → Option (V19FirstHitContinuation.Native (C := C) A n R) → PMF Bool)

def fromSource (b : Bool) : Option (Row D) → PMF Bool
  | none => PMF.pure false
  | some p => (V19FirstHitContinuation.suffix A n R tick
      (some ⟨tape,p.transcript,p.control,p.state⟩) (horizon-tick)).bind (test b)

def captureAt : Option (Row D) → PMF (Option (Row D))
  | none => PMF.pure none
  | some p => ((D.capture tick p.transcript p.control p.memory).run p.state).map
    (Option.map fun (_,mem,s) => {p with state := s, memory := mem})

private theorem deadSuffix (j k : ℕ) :
    V19FirstHitContinuation.suffix (C := C) A n R j none k = PMF.pure none := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [V19FirstHitContinuation.suffix,ih,PMF.pure_bind,Process.advance]

theorem pending_source (early : tick < horizon) (b : Bool) (p : Option (Row D)) :
    pendingOrdinary D A n R tape (test b) horizon tick p =
      fromSource D A n R tape horizon tick test b p := by
  cases p with
  | none => rfl
  | some p =>
    let row : V19FirstHitContinuation.Native (C := C) A n R :=
      ⟨tape,p.transcript,p.control,p.state⟩
    change ((process C (R.protocol A.copies.protocol) n (R.valid n)).advance tick (some row)).bind
      (fun q => (V19FirstHitContinuation.suffix A n R (tick+1) q (horizon-(tick+1))).bind (test b)) =
      (V19FirstHitContinuation.suffix A n R tick (some row) (horizon-tick)).bind (test b)
    rw [show horizon-tick = (horizon-(tick+1))+1 by omega,
      suffix_first A n R tick,PMF.bind_bind]

theorem after_source (early : tick < horizon) (abort : ∀ b, test b none = PMF.pure false)
    (b : Bool) (p : Option (Row D)) :
    afterSource D A n R tape (test b) horizon tick p =
      (captureAt D tick p).bind (fromSource D A n R tape horizon tick test b) := by
  cases p with
  | none => simp [afterSource,captureAt,fromSource]
  | some p =>
    simp only [afterSource,emitBefore,PMF.bind_bind,captureAt,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨m,mem,s⟩
    · simp [OwfCommit.V19OrderedTransfer.finish, unfilteredPosition,deadSuffix,abort,fromSource]
    · simp only [fromSource,Option.map_some,PMF.bind_map]
      rw [show horizon-tick = (horizon-(tick+1))+1 by omega,
        suffix_first A n R tick,PMF.bind_bind]
      simp only [Process.advance,process,PMF.bind_map,Function.comp_def]
      apply congrArg (PMF.bind _)
      funext outcome
      rcases outcome with _ | ⟨x,c,ρ⟩
      · rfl
      · let t := p.transcript ++ [(x,wire A n R tape p.transcript x)]
        let ending (q : Option (V19FirstHitContinuation.Native (C := C) A n R)) :=
          (V19FirstHitContinuation.suffix A n R (tick+1) q (horizon-(tick+1))).bind (test b)
        change ending ((if R.valid n t then some (⟨t,c,ρ,mem⟩ : Row D) else none).map
            (fun q => ⟨tape,q.transcript,q.control,q.state⟩)) =
          ending (if R.valid n t then some ⟨tape,t,c,ρ⟩ else none)
        split <;> rfl

abbrev score : Option (Row D) → PMF Bool :=
  fun p => OpeningHybrid.guessLaw (fun b => fromSource D A n R tape horizon tick test b p)

theorem fixed_guess (choose : Predicate D A n) (active : Active A n) (early : tick < horizon)
    (abort : ∀ b, test b none = PMF.pure false) :
    let μ := (pruned D A n R choose tape active).run tick
    (sourceLoss D A n R choose active tape (test false) horizon tick -
      sourceLoss D A n R choose active tape (test true) horizon tick) / 2 =
      CompilerTarget.probability (μ.bind (score D A n R tape horizon tick test)) -
      CompilerTarget.probability ((μ.bind (captureAt D tick)).bind (score D A n R tape horizon tick test)) := by
  dsimp only
  unfold sourceLoss
  simp only [funext (pending_source D A n R tape horizon tick test early _),
    funext (after_source D A n R tape horizon tick test early abort _)]
  unfold score
  rw [← OpeningHybrid.guessLaw_mixture,← OpeningHybrid.guessLaw_mixture,OpeningHybrid.guessLaw_difference]
  simp only [PMF.bind_bind,CompilerTarget.probability]
  ring


section ToMask

open V19PublicKey
open private OwfCommit.V19OrderedTransfer.mask_inside from V19OrderedTransfer
open private OwfCommit.V19GuessEffect.completed from V19GuessEffect
open private OwfCommit.V19SourceGuessEffect.forgetRecord from V19SourceGuessEffect

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ)
private abbrev grid := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev H₀ := ((rule I f).protocol (grid I f).copies.protocol).rounds n
variable (normal : (grid I f).normal n = true) (i : Fin ((grid I f).copies.count n))
  (c : Fin ((grid I f).componentsPred n+1)) (negate : Bool) (tape : Tape (grid I f) n)
private abbrev src := V19SourceClock.boundary I.wire f n normal i
private abbrev mask := V19PreKeyExecution.boundary (grid I f) n i
private abbrev term := V19OriginalGap.terminal (C := C) (grid I f) n (rule I f) negate normal c
private abbrev Pos := V19FirstHitContinuation.Native (C := C) (grid I f) n (rule I f)

theorem suffix_append (A : Schedule) (n : ℕ) (R : PublicStop.Rule) (j k l : ℕ)
    (p : Option (V19FirstHitContinuation.Native (C := C) A n R)) :
    V19FirstHitContinuation.suffix A n R j p (k+l) =
      (V19FirstHitContinuation.suffix A n R j p k).bind
        (fun q => V19FirstHitContinuation.suffix A n R (j+k) q l) := by
  induction l with
  | zero => simp [V19FirstHitContinuation.suffix]
  | succ l ih =>
    rw [show k+(l+1) = (k+l)+1 by omega,V19FirstHitContinuation.suffix,ih,PMF.bind_bind]
    congr 1
    funext q
    rw [V19FirstHitContinuation.suffix, Nat.add_assoc]

def maskFrom : Option (Row D) → PMF (Option (V19SourceGuessEffect.Mask C))
  | none => PMF.pure none
  | some p => V19SourceGuessEffect.H I f n (rule I f) normal i ⟨tape,p.transcript,p.control,p.state⟩

def maskAccept (b : Bool) : Option (V19SourceGuessEffect.Mask C) → PMF Bool
  | none => PMF.pure false
  | some m => V19GuessEffect.acceptanceAtTape (grid I f) n (rule I f) negate normal c i
        tape m.transcript m.packet m.control m.state b

private theorem mask_end (b : Bool) (p : Option (Row D)) :
    ((NativeSenderOpening.process C ((rule I f).protocol ((grid I f).copies.protocol)) n ((rule I f).valid n)).advance
      (mask I f n i) (OwfCommit.V19SourceGuessEffect.forgetRecord I f n (rule I f) D tape p)).bind (fun q =>
        (V19FirstHitContinuation.suffix (grid I f) n (rule I f) (mask I f n i+1) q
          (H₀ I f n - (mask I f n i+1))).bind (term I f n normal c negate b)) =
    (V19SourceGuessEffect.sendMask I f n (rule I f) i
      (OwfCommit.V19SourceGuessEffect.forgetRecord I f n (rule I f) D tape p)).bind
        (maskAccept I f n normal i c negate tape b) := by
  cases p with
  | none =>
    simp [OwfCommit.V19SourceGuessEffect.forgetRecord,Process.advance,V19SourceGuessEffect.sendMask,maskAccept,deadSuffix,V19OriginalGap.terminal]
  | some p =>
    simp only [OwfCommit.V19SourceGuessEffect.forgetRecord,Option.map_some, Process.advance, process,V19SourceGuessEffect.sendMask,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨m,ctrl,ρ⟩
    · simp [NativeSenderOpening.reply,deadSuffix,term,V19OriginalGap.terminal,maskAccept]
    · have recv : NativeSenderOpening.reply C ((rule I f).protocol (grid I f).copies.protocol) n
          ((rule I f).valid n) ⟨tape,p.transcript,p.control,p.state⟩ (some (m,ctrl,ρ)) =
        OwfCommit.V19GuessEffect.completed (grid I f) n (rule I f) tape p.transcript m ctrl ρ := rfl
      rw [recv]
      change _ = V19GuessEffect.acceptanceAtTape (grid I f) n (rule I f) negate normal c i
        tape p.transcript m ctrl ρ b
      rw [V19GuessEffect.acceptanceAtTape_law]

theorem source_to_mask (b : Bool) (p : Option (Row D)) :
    fromSource D (grid I f) n (rule I f) tape (H₀ I f n) (src I f n normal i) (term I f n normal c negate) b p =
      (maskFrom I f D n normal i tape p).bind (maskAccept I f n normal i c negate tape b) := by
  cases p with
  | none => simp [fromSource,maskFrom,maskAccept]
  | some p =>
    let row := OwfCommit.V19SourceGuessEffect.forgetRecord I f n (rule I f) D tape (some p)
    let prefixLaw := V19FirstHitContinuation.suffix (grid I f) n (rule I f)
      (src I f n normal i) row (mask I f n i-src I f n normal i)
    have left : src I f n normal i ≤ mask I f n i := V19SourceClock.boundary_le_preKey I.wire f n normal i
    have right : mask I f n i < H₀ I f n := OwfCommit.V19OrderedTransfer.mask_inside I.wire f n normal i
    simp only [fromSource,maskFrom,V19SourceGuessEffect.H]
    rw [show H₀ I f n-src I f n normal i =
        (mask I f n i-src I f n normal i) + ((H₀ I f n-(mask I f n i+1))+1) by omega,
      suffix_append, Nat.add_sub_of_le left,PMF.bind_bind,PMF.bind_bind]
    change prefixLaw.bind (fun q => (V19FirstHitContinuation.suffix (grid I f) n (rule I f)
      (mask I f n i) q (H₀ I f n-(mask I f n i+1)+1)).bind (term I f n normal c negate b)) =
      prefixLaw.bind (fun q => (V19SourceGuessEffect.sendMask I f n (rule I f) i q).bind
        (maskAccept I f n normal i c negate tape b))
    have split : _ = prefixLaw := V19SourceGuessEffect.interval_forget I f n (rule I f) D tape
      (src I f n normal i) (mask I f n i-src I f n normal i) (some p)
    rw [← split,PMF.bind_map,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext q
    simp only [Function.comp_def]
    rw [suffix_first, PMF.bind_bind]
    exact mask_end I f D n normal i c negate tape b q


def maskGuess : Option (V19SourceGuessEffect.Mask C) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some m => V19GuessEffect.guessAtTape (grid I f) n (rule I f) negate normal c i
        tape m.transcript m.packet m.control m.state

theorem score_to_mask (p : Option (Row D)) :
    score D (grid I f) n (rule I f) tape (H₀ I f n) (src I f n normal i) (term I f n normal c negate) p =
      (maskFrom I f D n normal i tape p).bind (maskGuess I f n normal i c negate tape) := by
  unfold score
  simp only [source_to_mask,OpeningHybrid.guessLaw_mixture]
  apply congrArg (PMF.bind _)
  funext m
  cases m with
  | none =>
    unfold OpeningHybrid.guessLaw
    simp only [maskAccept,maskGuess,PMF.pure_map]
    simp
  | some m => rfl
end ToMask

end
end NativeClock

namespace NativeReplay

open CompilerTarget PrefixExecution NativeSenderOpening ProverInstruments V19PublicKey
open V19PrivateStopping V19FutureTape V19FreshParent V19KeyInjection
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19FreshParent.interval_clock from V19FreshParent

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (R : PublicStop.Rule)

private abbrev A := V19Grid.schedule I.wire f
variable (normal : (A I f).normal n = true) (i : Fin ((A I f).copies.count n))
  (negate : Bool) (component : Fin ((A I f).componentsPred n+1))

private abbrev src := V19FreshParent.sourceCut I.wire f n normal i
private abbrev cut := V19PreKeyExecution.boundary (A I f) n i
private abbrev width := V19FutureTape.firstWidth I.wire f n normal i
private abbrev fits := V19FutureTape.firstWidth_le I.wire f n normal i
private abbrev Past := V19ResampledTrial.PastTape I f n i normal
private abbrev Fresh := V19GuessEffect.FreshCoins I f n normal i
private abbrev Parent := V19FreshParent.Parents I.wire f n normal i
private abbrev Leaf := V19FreshParent.LeafPast I.wire f n normal i

def fullTape (past : Past I f n normal i) (z : Fresh I f n normal i) : Tape (A I f) n :=
  join (A I f) n i (fits I f n normal i) z.1 past z.2

def scoreAtTape (tape : Tape (A I f) n) : Option (V19SourceGuessEffect.Mask C) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some m => V19GuessEffect.guessAtTape (A I f) n R negate normal component i tape
    m.transcript m.packet m.control m.state

private theorem interval_congr (x y : Tape (A I f) n) (j k : ℕ) (row : Option (Row D))
    (clock : ∀ p, row = some p → p.transcript.length = j)
    (before : j+k ≤ cut I f n i)
    (reply : ∀ t, t.length < cut I f n i → ∀ m, wire (A I f) n R x t m = wire (A I f) n R y t m) :
    V19OrderedSuffix.interval (A I f) n D R x j row k = V19OrderedSuffix.interval (A I f) n D R y j row k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let μ := V19OrderedSuffix.interval (A I f) n D R x j row k
    rw [V19OrderedSuffix.interval,V19OrderedSuffix.interval,← ih (by omega)]
    change μ.bind _ = μ.bind _
    rw [← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
    apply congrArg (PMF.bindOnSupport μ)
    funext p seen
    cases p with
    | none => rfl
    | some p =>
      have late := OwfCommit.V19FreshParent.interval_clock I.wire f D R n x j k row clock seen
      simp only [V19OrderedSuffix.ordinary]
      apply congrArg (fun q => ((C.send (j+k) p.transcript p.control).run p.state).map q)
      funext out
      rcases out with _ | ⟨m,c,s⟩
      · rfl
      · change answer D n R p.transcript ⟨m,c,s,p.memory⟩ (wire (A I f) n R x p.transcript m) =
          answer D n R p.transcript ⟨m,c,s,p.memory⟩ (wire (A I f) n R y p.transcript m)
        rw [reply p.transcript (by omega)]

private theorem mask_tape (leaf : Leaf I f n normal i) (parent : Parent I f n normal i)
    (z : Fresh I f n normal i) (p : Row D) (clock : p.transcript.length = src I f n normal i) :
    V19SourceGuessEffect.HRecorded I f n R normal i D
        (fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z) p =
      V19SourceGuessEffect.HRecorded I f n R normal i D
        (V19FreshParent.tape I.wire f n normal i (V19FreshParent.blankLeaves I.wire f n normal i) parent) p := by
  unfold V19SourceGuessEffect.HRecorded
  change (V19OrderedSuffix.interval (A I f) n D R _ (src I f n normal i) (some p)
    (cut I f n i-src I f n normal i)).bind _ = _
  let x := fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z
  let y := V19FreshParent.tape I.wire f n normal i leaf parent
  have lt : src I f n normal i ≤ cut I f n i := V19SourceClock.boundary_le_preKey I.wire f n normal i
  have round : ∀ q : Row D, some p = some q → q.transcript.length = src I f n normal i := by
    intro q eq; cases eq; exact clock
  have first := V19FutureTape.reply_before (A I f) n i R (fits I f n normal i) normal
    (V19FutureTape.selected_first_reply I.wire f n normal i)
    z.1 true ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z.2
    (blankFuture (A I f) n i (width I f n normal i))
  have h := interval_congr I f D n R i x y (src I f n normal i) (cut I f n i-src I f n normal i)
    (some p) round (by omega) first
  rw [h]
  apply congrArg (fun μ => PMF.bind μ _)
  exact V19FreshParent.interval_between I.wire f D R n normal i leaf
    (V19FreshParent.blankLeaves I.wire f n normal i) parent
    (src I f n normal i) (cut I f n i-src I f n normal i) (some p) round le_rfl (Nat.add_sub_of_le lt).le

private theorem mask_clock (x : Tape (A I f) n) (p : Row D)
    (clock : p.transcript.length = src I f n normal i)
    {m : V19SourceGuessEffect.Mask C}
    (live : some m ∈ (V19SourceGuessEffect.HRecorded I f n R normal i D x p).support) :
    m.transcript.length = cut I f n i := by
  unfold V19SourceGuessEffect.HRecorded at live
  obtain ⟨row,arrived,seen⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  cases row with
  | none => simp [PMF.pure_map] at seen
  | some row =>
    have atMask := OwfCommit.V19FreshParent.interval_clock I.wire f D R n x
      (src I f n normal i) (cut I f n i-src I f n normal i) (some p)
      (fun q eq => (congrArg (fun z : Row D => z.transcript.length) (Option.some.inj eq)).symm.trans clock) arrived
    have leCut := V19SourceClock.boundary_le_preKey I.wire f n normal i
    rw [Nat.add_sub_of_le leCut] at atMask
    simp only [V19PostMaskCut.sendMask,PMF.map_comp] at seen
    obtain ⟨out,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases out with _ | ⟨m',c,s⟩
    · cases eq
    · obtain rfl := Option.some.inj eq
      exact atMask

private theorem scoreAtTape_eq (past : Past I f n normal i) (z : Fresh I f n normal i)
    {m : Option (V19SourceGuessEffect.Mask C)} (clock : ∀ q, m = some q → cut I f n i ≤ q.transcript.length) :
    scoreAtTape I f n R normal i negate component (fullTape I f n normal i past z) m =
      scoreAtTape I f n R normal i negate component (V19GuessEffect.receiverTape I f n normal i z) m := by
  cases m with
  | none => rfl
  | some m =>
    exact V19GuessEffect.guessAtTape_congr I f n R negate normal component i _ _
      (V19ResampledTrial.sameFuture_join I f n i normal z.1 past (V19ResampledTrial.blankPast I f n i normal) z.2)
      m.transcript m.packet m.control m.state (clock m rfl)

/-- Unread receiver coins in the actual native score can be resampled at the
source using one fresh parent tape and one fresh post-mask tape. -/
theorem continuation_replay (leaf : Leaf I f n normal i) (p : Row D)
    (clock : p.transcript.length = src I f n normal i) :
    ((PMF.uniformOfFintype (Parent I f n normal i)).bind fun parent =>
      (PMF.uniformOfFintype (Fresh I f n normal i)).bind fun z =>
        let full := fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z
        (V19SourceGuessEffect.HRecorded I f n R normal i D full p).bind
          (scoreAtTape I f n R normal i negate component full)) =
    ((PMF.uniformOfFintype (Parent I f n normal i)).bind fun parent =>
      (V19SourceGuessEffect.HRecorded I f n R normal i D
        (V19FreshParent.tape I.wire f n normal i (V19FreshParent.blankLeaves I.wire f n normal i) parent) p).bind
          (V19SourceGuessEffect.scoreMask I f n R normal i negate component)) := by
  apply congrArg (PMF.bind _)
  funext parent
  let μ := V19SourceGuessEffect.HRecorded I f n R normal i D
    (V19FreshParent.tape I.wire f n normal i (V19FreshParent.blankLeaves I.wire f n normal i) parent) p
  simp only [mask_tape I f D n R normal i leaf parent _ p clock]
  change ((PMF.uniformOfFintype (Fresh I f n normal i)).bind fun z =>
      μ.bind (scoreAtTape I f n R normal i negate component
        (fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z))) =
      μ.bind _
  rw [PMF.bind_comm]
  rw [← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport μ)
  funext row live
  have replace (z : Fresh I f n normal i) := scoreAtTape_eq I f n R normal i negate component
    ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z
    (m := row) (fun q eq => by
      rw [eq] at live
      exact (mask_clock I f D n R normal i _ p clock live).ge)
  simp only [replace]
  cases row with
  | none => simp [scoreAtTape,V19SourceGuessEffect.scoreMask,PMF.bind_const]
  | some m => rfl

theorem continuation_born (leaf : Leaf I f n normal i) (p : Row D)
    (clock : p.transcript.length = src I f n normal i) :
    CompilerTarget.probability ((PMF.uniformOfFintype (Parent I f n normal i)).bind fun parent =>
      (PMF.uniformOfFintype (Fresh I f n normal i)).bind fun z =>
        let full := fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z
        (V19SourceGuessEffect.HRecorded I f n R normal i D full p).bind
          (scoreAtTape I f n R normal i negate component full)) =
    OpeningHybrid.born (V19SourceGuessEffect.mixedEffect I f n R normal i negate component
      (V19FreshParent.parentTapeLaw I f n normal i) p.transcript p.control) p.state.density := by
  rw [continuation_replay I f D n R normal i negate component leaf p clock]
  exact V19FreshParent.parentEffect I f D R n normal i negate component p


open private OwfCommit.V19GuessEffect.allCoins from V19GuessEffect

variable (choose : Predicate D (A I f) n) (active : Active (A I f) n)

def prior (leaf : Leaf I f n normal i) : PMF (Option (Row D)) :=
  (pruned D (A I f) n R choose (V19FreshParent.tape I.wire f n normal i leaf
    (V19FreshParent.blankParents I.wire f n normal i)) active).run (src I f n normal i)

private theorem prior_full_eq (leaf : Leaf I f n normal i) (parent : Parent I f n normal i)
    (z : Fresh I f n normal i) :
    (pruned D (A I f) n R choose
      (fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)) z)
      active).run (src I f n normal i) = prior I f D n R normal i choose active leaf := by
  let p := (V19FreshParent.layout I.wire f n normal i).symm (leaf,parent)
  let blank := V19FreshParent.tape I.wire f n normal i leaf parent
  have equal := V19FutureTape.reply_before (A I f) n i R (fits I f n normal i) normal
    (V19FutureTape.selected_first_reply I.wire f n normal i)
    z.1 true p z.2 (blankFuture (A I f) n i (width I f n normal i))
  have earlier := V19SourceClock.boundary_le_preKey I.wire f n normal i
  calc
    _ = (pruned D (A I f) n R choose blank active).run (src I f n normal i) :=
      V19PendingPrefix.run_congr_before D (A I f) n R choose active _ _ _ (fun t ht m => equal t (ht.trans_le earlier) m)
    _ = _ := V19PendingPrefix.run_congr_before D (A I f) n R choose active _ _ _
      (V19FreshParent.reply_before_source I.wire f n normal i R leaf parent
        (V19FreshParent.blankParents I.wire f n normal i))

def tapeScore (tape : Tape (A I f) n) : Option (Row D) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some p => (V19SourceGuessEffect.HRecorded I f n R normal i D tape p).bind
      (scoreAtTape I f n R normal i negate component tape)

def sourceScore : Option (Row D) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some p => (PMF.uniformOfFintype (Parent I f n normal i)).bind fun parent =>
      (V19SourceGuessEffect.HRecorded I f n R normal i D
        (V19FreshParent.tape I.wire f n normal i (V19FreshParent.blankLeaves I.wire f n normal i) parent) p).bind
        (V19SourceGuessEffect.scoreMask I f n R normal i negate component)

private def splitAll : Tape (A I f) n ≃ Leaf I f n normal i × (Parent I f n normal i × Fresh I f n normal i) :=
  (OwfCommit.V19GuessEffect.allCoins I f n normal i).trans
    ((Equiv.prodCongr (V19FreshParent.layout I.wire f n normal i) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))

/-- Every endpoint has its original prefix, capture, and abort weights. -/
theorem weighted_replay (op : Option (Row D) → PMF (Option (Row D)))
    (keepsClock : ∀ x, ∀ y ∈ (op x).support, ∀ q, y = some q →
      ∃ p : Row D, x = some p ∧ q.transcript.length = p.transcript.length) :
    ((PMF.uniformOfFintype (Tape (A I f) n)).bind fun tape =>
      ((pruned D (A I f) n R choose tape active).run (src I f n normal i)).bind fun p =>
        (op p).bind (tapeScore I f D n R normal i negate component tape)) =
    ((PMF.uniformOfFintype (Leaf I f n normal i)).bind fun leaf =>
      (prior I f D n R normal i choose active leaf).bind fun p =>
        (op p).bind (sourceScore I f D n R normal i negate component)) := by
  rw [← PermutationDecoder.map_uniform (splitAll I f n normal i).symm,
    PMF.bind_map, NativeTape.Reader.uniform_pair, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext leaf
  rw [PMF.bind_map]
  change ((PMF.uniformOfFintype (Parent I f n normal i × Fresh I f n normal i)).bind fun z =>
      let full := fullTape I f n normal i ((V19FreshParent.layout I.wire f n normal i).symm (leaf,z.1)) z.2
      ((pruned D (A I f) n R choose full active).run (src I f n normal i)).bind fun p =>
        (op p).bind (tapeScore I f D n R normal i negate component full)) = _
  simp only [prior_full_eq I f D n R normal i choose active]
  rw [PMF.bind_comm]
  rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport _)
  funext p reached
  rw [PMF.bind_comm]
  rw [← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
  apply congrArg (PMF.bindOnSupport _)
  funext q live
  cases q with
  | none => simp [tapeScore,sourceScore,PMF.bind_const]
  | some q =>
    obtain ⟨p',eq,clock⟩ := keepsClock p _ live q rfl
    subst p
    have hr : p'.transcript.length = src I f n normal i :=
      (V19PendingPrefix.supported D (A I f) n R choose active _ _ reached).1
    rw [NativeTape.Reader.uniform_pair, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    exact continuation_replay I f D n R normal i negate component leaf q (clock.trans hr)

theorem pure_keepsClock :
    ∀ (x : Option (Row D)), ∀ y ∈ (PMF.pure x).support, ∀ q, y = some q →
      ∃ p : Row D, x = some p ∧ q.transcript.length = p.transcript.length := by
  rintro x y live q rfl
  exact ⟨q,((PMF.mem_support_pure_iff ..).mp live).symm,rfl⟩

theorem capture_keepsClock :
    ∀ (x : Option (Row D)), ∀ y ∈ (V19FreshParent.captureSource I.wire f D n normal i x).support, ∀ q,
      y = some q → ∃ p : Row D, x = some p ∧ q.transcript.length = p.transcript.length := by
  rintro (_ | p) y live q rfl
  · simp [V19FreshParent.captureSource] at live
  · simp only [V19FreshParent.captureSource] at live
    obtain ⟨out,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp live
    rcases out with _ | ⟨m,rec,s⟩
    · cases same
    · obtain rfl := Option.some.inj same
      exact ⟨p,rfl,rfl⟩

theorem sourceScore_born (p : Row D) :
    CompilerTarget.probability (sourceScore I f D n R normal i negate component (some p)) =
      OpeningHybrid.born (V19SourceGuessEffect.mixedEffect I f n R normal i negate component
        (V19FreshParent.parentTapeLaw I f n normal i) p.transcript p.control) p.state.density :=
  V19FreshParent.parentEffect I f D R n normal i negate component p

end
end NativeReplay

section Native

open CompilerTarget NativeSenderOpening RecorderInstrument V19NativeCoverage V19PrivateStopping
open V19PublicKey V19KeyInjection

open private OwfCommit.V19HeavyCapturedCut.recording from V19HeavyCapturedCut
open private OwfCommit.V19OriginalGap.difference_weighted from V19OriginalGap
open private OwfCommit.V19OrderedTransfer.mask_inside from V19OrderedTransfer
open private OwfCommit.V19GuessEffect.bindAtom from V19GuessEffect
open private OwfCommit.V19ParentCountingLaw.choose from V19ParentCountingLaw

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev rule := V19Abort.rule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Component := Fin ((A I f).componentsPred n+1)
private abbrev Repetition := Fin ((A I f).repetitionsPred n+1)

variable (normal : (A I f).normal n = true)
  {W T sites padded estimates seeds indices fingerprints : ℕ}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]
  {Ω E : Type} [Fintype Ω] [Fintype E]
  (ops : Copy I f n → Transcript → C.Control →
    Operations sites padded C.memory estimates seeds indices fingerprints (Bits (d n)))

private abbrev Raw := V19RawSource.Raw T padded estimates seeds indices fingerprints

variable (init : Copy I f n → Raw (T := T) (padded := padded) (estimates := estimates)
    (seeds := seeds) (indices := indices) (fingerprints := fingerprints))
  (base : Copy I f n → Transcript → Message → C.Control →
    Raw (T := T) (padded := padded) (estimates := estimates) (seeds := seeds)
      (indices := indices) (fingerprints := fingerprints) → Plan Ω E (Bits (F.width n)) C.memory)
  (c : Component I f n) (i : Copy I f n) (negate : Bool)

local notation "D₀" => (OwfCommit.V19HeavyCapturedCut.recording I f C n normal ops init base c (W := W))
local notation "prior₀" => (V19HeavyCapturedCut.before I f C n normal ops init base c i (W := W))
local notation "capture₀" => (V19HeavyCapturedCut.capture I f C n normal ops init base c i (W := W))

/-- The unrecorded source continuation draws genuinely fresh parent coins
and uses the native fair post-mask test. -/
def nativeTest (t : Transcript) (ctrl : C.Control) (s : State C.memory) : PMF Bool :=
  (V19FreshParent.parentTapeLaw I f n normal i).bind fun tape =>
    (V19SourceGuessEffect.H I f n (rule I f) normal i ⟨tape,t,ctrl,s⟩).bind
      (V19SourceGuessEffect.scoreMask I f n (rule I f) normal i negate c)

theorem nativeTest_born (t : Transcript) (ctrl : C.Control) (s : State C.memory) :
    prob (nativeTest I f C n normal c i negate t ctrl s) =
      OpeningHybrid.born (V19SourceGuessEffect.mixedEffect I f n (rule I f) normal i negate c
        (V19FreshParent.parentTapeLaw I f n normal i) t ctrl) s.density :=
  V19SourceGuessEffect.mixedEffect_atom I f n (rule I f) normal i negate c _ t ctrl s

def onSource : Option (Row D₀) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some p => nativeTest I f C n normal c i negate p.transcript p.control p.state

/-- Signed marginal change on the same captured row with its physical
continuation. A prefix abort has zero change in its fair score. -/
def localLoss (p : Option (Row D₀)) : ℝ :=
  prob (onSource I f C n normal ops init base c i negate p) -
    prob ((capture₀ p).bind (onSource I f C n normal ops init base c i negate))

theorem localLoss_live (p : Row D₀) :
    localLoss I f C n normal ops init base c i negate (some p) =
      prob (nativeTest I f C n normal c i negate p.transcript p.control p.state) -
      prob (capturedScore (T := T) (ops i p.transcript p.control) ⟨true,p.state⟩
        (nativeTest I f C n normal c i negate p.transcript p.control)) := by
  unfold localLoss V19HeavyCapturedCut.capture capturedScore
  simp only [onSource,PMF.bind_map]
  congr 2
  congr 1
  funext out
  unfold V19HeavyCapturedCut.handoff
  cases h : out.terminal <;>
    simp only [Function.comp_apply,h,Option.map_none,Option.map_some,onSource,terminalScore]

theorem localLoss_le (p : Option (Row D₀)) {η δ repairError : ℝ}
    (nonneg : 0 ≤ ((T-1 : ℕ) : ℝ) * (2*η+2*repairError) + (η+2*δ))
    (E : ∀ row, p = some row → EstimatorBounds (ops i row.transcript row.control)
      (nativeTest I f C n normal c i negate row.transcript row.control) η δ repairError) :
    localLoss I f C n normal ops init base c i negate p ≤
      ((T-1 : ℕ) : ℝ) * (2*η+2*repairError) + (η+2*δ) := by
  cases p with
  | none => simpa [localLoss,V19HeavyCapturedCut.capture] using nonneg
  | some p =>
    rw [localLoss_live]
    exact capture_le (ops i p.transcript p.control) ⟨true,p.state⟩ _ (E p rfl)

/-- The physical source score difference is weighted by the original
pre-capture row law, including its failed rows. -/
theorem captured_difference_eq_mean {k : ℕ} (index : Fin k ≃ (prior₀).support) :
    prob ((prior₀).bind (onSource I f C n normal ops init base c i negate)) -
    prob (((prior₀).bind capture₀).bind (onSource I f C n normal ops init base c i negate)) =
      V19MarkedMass.mean prior₀ index (localLoss I f C n normal ops init base c i negate) := by
  rw [PMF.bind_bind]
  exact OwfCommit.V19OriginalGap.difference_weighted prior₀ index _ _

private abbrev active := componentActive (A I f) n c
private abbrev choose : Predicate D₀ (A I f) n :=
  fun j t m mem => V19ScheduledRecorder.choose I f n j t m mem.lists
private abbrev atSource := V19FreshParent.sourceCut I.wire f n normal i
private abbrev horizon := ((rule I f).protocol (A I f).copies.protocol).rounds n
private abbrev nativeTerminal := V19OriginalGap.terminal (C := C) (A I f) n (rule I f) negate normal c

private theorem fullScore (tape : Tape (A I f) n) (p : Option (Row D₀)) :
    NativeClock.score D₀ (A I f) n (rule I f) tape (horizon I f n) (atSource I f n normal i)
      (nativeTerminal I f C n normal c negate) p =
    NativeReplay.tapeScore I f D₀ n (rule I f) normal i negate c tape p := by
  rw [NativeClock.score_to_mask I f D₀ n normal i c negate tape p]
  cases p with
  | none => simp [NativeClock.maskFrom,NativeClock.maskGuess,NativeReplay.tapeScore]
  | some p =>
    simp only [NativeClock.maskFrom,NativeReplay.tapeScore,V19SourceGuessEffect.H_recorded]
    rfl

private theorem replayScore :
    NativeReplay.sourceScore I f D₀ n (rule I f) normal i negate c =
      onSource I f C n normal ops init base c i negate := by
  funext p
  cases p with
  | none => rfl
  | some p =>
    simp only [NativeReplay.sourceScore,onSource,nativeTest,V19FreshParent.parentTapeLaw,
      PMF.bind_map,V19SourceGuessEffect.H_recorded]
    rfl

private theorem prior_finite : (prior₀).support.Finite := by
  unfold V19HeavyCapturedCut.before
  rw [PMF.support_bind]
  apply (Set.toFinite _).biUnion
  intro leaf _
  exact V19PendingPrefix.finite _ _ _ _ _ _ _ _

def priorIndex :
    letI := (prior_finite I f C n normal ops init base c i (W := W)).fintype
    Fin (Fintype.card (prior₀).support) ≃ (prior₀).support :=
  letI : Fintype (prior₀).support := (prior_finite I f C n normal ops init base c i (W := W)).fintype
  (Fintype.equivFin (prior₀).support).symm

/-- The public repair term is the original-weighted difference of native
unrecorded scores, before and after the actual stopped capture. -/
theorem sourceGuessingLoss_eq_mean (j : Repetition I f n) :
    let i := V19MarkedDecomposition.componentCopies (A I f) n c j
    V19GuardedTransfer.sourceGuessingLoss I f C n normal (physicalOps I f C n ops)
        (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites)) some
        negate (W := W) c j =
      V19MarkedMass.mean (V19HeavyCapturedCut.before I f C n normal ops init base c i (W := W))
        (priorIndex I f C n normal ops init base c i (W := W))
        (localLoss I f C n normal ops init base c i negate) := by
  let i := V19MarkedDecomposition.componentCopies (A I f) n c j
  let tapes := PMF.uniformOfFintype (Tape (A I f) n)
  let μ := fun tape => (pruned D₀ (A I f) n (rule I f)
    (choose I f C n normal ops init base c) tape (active I f n c)).run (atSource I f n normal i)
  let cut := V19FreshParent.captureSource I.wire f D₀ n normal i
  let score := fun tape => NativeReplay.tapeScore I f D₀ n (rule I f) normal i negate c tape
  have early : atSource I f n normal i < horizon I f n :=
    (V19SourceClock.boundary_le_preKey I.wire f n normal i).trans_lt
      (OwfCommit.V19OrderedTransfer.mask_inside I.wire f n normal i)
  have fixed (tape : Tape (A I f) n) :
      V19OrderedTransfer.fixedSourceLossFor I.wire f n normal c D₀
        (choose I f C n normal ops init base c) tape (nativeTerminal I f C n normal c negate) j =
      prob ((μ tape).bind (score tape)) - prob (((μ tape).bind cut).bind (score tape)) := by
    have law := NativeClock.fixed_guess D₀ (A I f) n (rule I f) tape (horizon I f n)
      (atSource I f n normal i) (nativeTerminal I f C n normal c negate)
      (choose I f C n normal ops init base c) (active I f n c) early (fun _ => rfl)
    dsimp only at law
    rw [funext (fullScore I f C n normal ops init base c i negate tape)] at law
    exact law
  have avg (read : Tape (A I f) n → PMF Bool) :
      prob (tapes.bind read) = ∑ tape, (tapes tape).toReal * prob (read tape) :=
    OwfCommit.V19GuessEffect.bindAtom tapes read true
  have pre := NativeReplay.weighted_replay I f D₀ n (rule I f) normal i negate c
    (choose I f C n normal ops init base c) (active I f n c) PMF.pure (NativeReplay.pure_keepsClock D₀)
  have post := NativeReplay.weighted_replay I f D₀ n (rule I f) normal i negate c
    (choose I f C n normal ops init base c) (active I f n c) cut
    (NativeReplay.capture_keepsClock I f D₀ n normal i)
  simp only [PMF.pure_bind] at pre
  rw [replayScore I f C n normal ops init base c i negate] at pre post
  have enabled := V19PendingSelection.copy_active I f n c j
  have handoff : cut = V19HeavyCapturedCut.capture I f C n normal ops init base c i (W := W) :=
    V19HeavyCapturedCut.capture_eq I f C n normal ops init base c i enabled
  dsimp only
  unfold V19GuardedTransfer.sourceGuessingLoss V19OrderedTransfer.sourceGuessingLossFor
  change (∑ tape, (tapes tape).toReal *
    V19OrderedTransfer.fixedSourceLossFor I.wire f n normal c D₀
      (choose I f C n normal ops init base c) tape (nativeTerminal I f C n normal c negate) j) = _
  simp only [fixed,mul_sub,Finset.sum_sub_distrib]
  rw [← avg (fun tape => (μ tape).bind (score tape)),
    ← avg (fun tape => ((μ tape).bind cut).bind (score tape))]
  have pre' : (tapes.bind fun tape => (μ tape).bind (score tape)) =
      (V19HeavyCapturedCut.before I f C n normal ops init base c i (W := W)).bind
        (onSource I f C n normal ops init base c i negate) := by
    simpa only [tapes,μ,score,NativeReplay.prior,V19HeavyCapturedCut.before,
      OwfCommit.V19ParentCountingLaw.choose,choose,← PMF.bind_bind] using pre
  have post' : (tapes.bind fun tape => ((μ tape).bind cut).bind (score tape)) =
      (((V19HeavyCapturedCut.before I f C n normal ops init base c i (W := W)).bind
        (V19HeavyCapturedCut.capture I f C n normal ops init base c i (W := W))).bind
        (onSource I f C n normal ops init base c i negate)) := by
    rw [handoff] at post ⊢
    simpa only [tapes,μ,score,NativeReplay.prior,V19HeavyCapturedCut.before,
      OwfCommit.V19ParentCountingLaw.choose,choose,← PMF.bind_bind] using post
  rw [pre',post']
  exact captured_difference_eq_mean I f C n normal ops init base c i negate
    (priorIndex I f C n normal ops init base c i (W := W))

/-- The native source summand has the CMSZ budget on the original weights.
Only reached source entrances require the primitive estimator guarantees. -/
theorem sourceGuessingLoss_le (j : Repetition I f n) {η δ repairError : ℝ}
    (nonneg : 0 ≤ ((T-1 : ℕ) : ℝ) * (2*η+2*repairError) + (η+2*δ))
    (realizes : let i := V19MarkedDecomposition.componentCopies (A I f) n c j
      ∀ p : Row D₀, some p ∈ (V19HeavyCapturedCut.before I f C n normal ops init base c i (W := W)).support →
        EstimatorBounds (ops i p.transcript p.control)
          (nativeTest I f C n normal c i negate p.transcript p.control) η δ repairError) :
    V19GuardedTransfer.sourceGuessingLoss I f C n normal (physicalOps I f C n ops)
        (rawInit I f n init (sites := sites)) (rawBase I f C n base (sites := sites)) some
        negate (W := W) c j ≤
      ((T-1 : ℕ) : ℝ) * (2*η+2*repairError) + (η+2*δ) := by
  let i := V19MarkedDecomposition.componentCopies (A I f) n c j
  rw [sourceGuessingLoss_eq_mean I f C n normal ops init base c negate j]
  let prior := V19HeavyCapturedCut.before I f C n normal ops init base c i (W := W)
  let e := priorIndex I f C n normal ops init base c i (W := W)
  let budget := ((T-1 : ℕ) : ℝ) * (2*η+2*repairError) + (η+2*δ)
  change V19MarkedMass.mean prior e _ ≤ budget
  unfold V19MarkedMass.mean
  rw [← one_mul budget,← ProverResponseLaw.prefixWeight_sum prior e,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply localLoss_le I f C n normal ops init base c i negate _ nonneg
  intro p eq
  exact realizes p (eq ▸ (e k).property)

end Native

end
end OwfCommit.V19HeavySourceRepairLaw
