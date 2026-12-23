import V19GuessEffect
import V19OrderedSuffix

/-! Pull back the actual fair root guessing test through the native parent
exchanges and the sender's mask emission. -/
namespace OwfCommit.V19SourceGuessEffect

open Matrix CompilerTarget TwoPhaseCommitment NativeSenderOpening ProverInstruments
open V19KeyInjection V19PublicKey V19NativeTrial
open scoped Classical ENNReal

noncomputable section

variable {F : NativeTargetHash.Family} {d : ℕ → ℕ} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ) (R : PublicStop.Rule)

private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
abbrev Pos := Position C (P I f R) n

variable (normal : (A I f).normal n = true) (i : Fin ((A I f).copies.count n))
  (negate : Bool) (component : Fin ((A I f).componentsPred n+1))

abbrev sourceClock := V19SourceClock.boundary I.wire f n normal i
abbrev maskClock := V19PreKeyExecution.boundary (A I f) n i

structure Mask (C : Circuit) where
  transcript : Transcript
  packet : Message
  control : C.Control
  state : State C.memory

/-- Emit the physical mask without calling the receiver's key reply. -/
def sendMask : Option (Pos I f n R (C := C)) → PMF (Option (Mask C))
  | none => PMF.pure none
  | some p => ((C.send (maskClock I f n i) p.transcript p.control).run p.state).map
    (Option.map fun (msg,c,s) => ⟨p.transcript,msg,c,s⟩)

/-- The source-to-mask channel is the native sender with the intervening
public replies on the given tape. The final send emits the mask alone. -/
def H (p : Pos I f n R (C := C)) : PMF (Option (Mask C)) :=
  (V19FirstHitContinuation.suffix (A I f) n R (sourceClock I f n normal i) (some p)
    (maskClock I f n i - sourceClock I f n normal i)).bind (sendMask I f n R i)

def scoreMask : Option (Mask C) → PMF Bool
  | none => PMF.uniformOfFintype Bool
  | some m => V19GuessEffect.fairGuess I f n R negate normal component i m.transcript m.packet m.control m.state

private def taggedScore : Option (Mask C) → PMF (Option Bool)
  | none => PMF.pure none
  | some m => (scoreMask I f n R normal i negate component (some m)).map some

private def rootEffect (t : Transcript) (report : Option (Message × C.Control)) (x : Option Bool) : Operator C.memory :=
  match report, x with
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some (m,c), some b =>
    let E := V19GuessEffect.binaryEffect I f n R negate normal component i t m c
    if b then E else 1-E

private theorem bool_complement (q : PMF Bool) : (q false).toReal = 1 - (q true).toReal := by
  have h := q.tsum_coe
  rw [tsum_fintype,Fintype.sum_bool] at h
  have realH := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (q.apply_ne_top true) (q.apply_ne_top false),ENNReal.toReal_one] at realH
  linarith

private theorem root_atom (t : Transcript) (report : Option (Message × C.Control)) (s : State C.memory) (x : Option Bool) :
    ((taggedScore I f n R normal i negate component (report.map fun (m,c) => ⟨t,m,c,s⟩)) x).toReal =
      OpeningHybrid.born (rootEffect I f n R normal i negate component t report x) s.density := by
  rcases report with _ | ⟨m,c⟩
  · cases x <;> simp [taggedScore,rootEffect,OpeningHybrid.born,s.normalized]
  · let q := V19GuessEffect.fairGuess I f n R negate normal component i t m c s
    let E := V19GuessEffect.binaryEffect I f n R negate normal component i t m c
    change (((q.map some) x).toReal) = _
    have atom : (q true).toReal = OpeningHybrid.born E s.density :=
      V19GuessEffect.binaryEffect_atom I f n R negate normal component i t m c s
    cases x with
    | none => simp [PMF.map_apply,tsum_fintype,rootEffect,OpeningHybrid.born]
    | some b =>
      cases b
      · rw [show (q.map some) (some false) = q false by simp [PMF.map_apply,tsum_fintype],bool_complement,atom]
        simp [rootEffect,OpeningHybrid.born,Matrix.sub_mul,Matrix.trace_sub,s.normalized,E]
      · simpa [PMF.map_apply,tsum_fintype,rootEffect] using atom

private theorem born_scale {s : ℕ} (E ρ : Operator s) (a : ℝ) :
    a * OpeningHybrid.born E ρ = OpeningHybrid.born E (a • ρ) := by
  simp [OpeningHybrid.born,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

private theorem pull_branch {D : Type} {s : ℕ} (action : Action D s) (ρ : State s) (o : Fin action.outcomes)
    (E : Operator s) : OpeningHybrid.born E (action.branch ρ o) =
      OpeningHybrid.born (∑ j, (action.instrument.kraus o j)ᴴ * E * action.instrument.kraus o j) ρ.density := by
  simp only [OpeningHybrid.born,Action.branch,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle
    (E * action.instrument.kraus o j) ρ.density (action.instrument.kraus o j)ᴴ

/-- The returned mask routes the Kraus branch to its own physical (P_ω).
The extra outcome tags an aborted exchange explicitly. -/
def maskRead : BornRead (C := C) (P := P I f R) (n := n) (X := Option Bool) where
  law p := (sendMask I f n R i (some p)).bind (taggedScore I f n R normal i negate component)
  effect _ t c x :=
    let action := C.send (maskClock I f n i) t c
    ∑ o, ∑ j, (action.instrument.kraus o j)ᴴ *
      rootEffect I f n R normal i negate component t (action.report o) x * action.instrument.kraus o j
  atom p x := by
    simp only [sendMask,Action.run,PMF.map_comp,PMF.bind_map,PMF.bind_apply,tsum_fintype]
    rw [ENNReal.toReal_sum]
    · simp only [OpeningHybrid.born,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum] at ⊢
      apply Finset.sum_congr rfl
      intro o _
      simp only [ENNReal.toReal_mul,Function.comp_apply,Option.map_map]
      let a := C.send (maskClock I f n i) p.transcript p.control
      change (a.outcomeLaw p.state o).toReal * ((taggedScore I f n R normal i negate component
        ((a.report o).map fun (m,c) => ⟨p.transcript,m,c,a.posterior p.state o⟩)) x).toReal = _
      rw [root_atom, born_scale,Action.weighted_posterior,pull_branch]
      simp only [OpeningHybrid.born,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
      rfl
    · intro o _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

def sourceRead : BornRead (C := C) (P := P I f R) (n := n) (X := Option Bool) :=
  (maskRead (C := C) I f n R normal i negate component).beforeSuffix none (R.valid n)
    (sourceClock I f n normal i) (maskClock I f n i - sourceClock I f n normal i)

theorem sourceRead_law (p : Pos I f n R (C := C)) :
    (sourceRead I f n R normal i negate component).law p =
      (H I f n R normal i p).bind (taggedScore I f n R normal i negate component) := by
  change (sourceRead I f n R normal i negate component).run none (some p) = _
  simp only [sourceRead,V19NativeTrial.beforeSuffix_run,H,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext row
  cases row with
  | none => simp [BornRead.run,sendMask,taggedScore]
  | some _ => rfl

/-- Heisenberg pullback of the native post-mask effect. Abort keeps a fair
guess, independently of which preceding exchange aborted. -/
def sourceEffect (tape : Tape (A I f) n) (t : Transcript) (c : C.Control) : Operator C.memory :=
  let pull := (sourceRead I f n R normal i negate component).effect tape t c
  pull (some true) + (1/2 : ℝ) • pull none

private theorem finish_atom (q : PMF (Option Bool)) :
    CompilerTarget.probability (q.bind (fun x => x.elim (PMF.uniformOfFintype Bool) PMF.pure)) =
      (q (some true)).toReal + (1/2 : ℝ) * (q none).toReal := by
  unfold CompilerTarget.probability
  rw [PMF.bind_apply,tsum_fintype,Fintype.sum_option,Fintype.sum_bool]
  have half : ((PMF.uniformOfFintype Bool) true).toReal = (1/2 : ℝ) := by
    norm_num [PMF.uniformOfFintype_apply]
  simp only [Option.elim_none,Option.elim_some,PMF.pure_apply,Bool.true_eq_false,ite_false,ite_true,mul_one,mul_zero,add_zero]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (q.apply_ne_top _) (PMF.apply_ne_top _ _)) (q.apply_ne_top _),
    ENNReal.toReal_mul,half]
  ring

theorem sourceEffect_atom (p : Pos I f n R (C := C)) :
    CompilerTarget.probability ((H I f n R normal i p).bind (scoreMask I f n R normal i negate component)) =
      OpeningHybrid.born (sourceEffect I f n R normal i negate component p.tape p.transcript p.control) p.state.density := by
  have finish : (H I f n R normal i p).bind (scoreMask I f n R normal i negate component) =
      ((sourceRead I f n R normal i negate component).law p).bind
        (fun x => x.elim (PMF.uniformOfFintype Bool) PMF.pure) := by
    rw [sourceRead_law,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext row
    cases row with
    | none => simp [scoreMask,taggedScore]
    | some _ =>
      rw [taggedScore,PMF.bind_map]
      exact (PMF.bind_pure _).symm
  rw [finish,finish_atom,(sourceRead I f n R normal i negate component).atom,
    (sourceRead I f n R normal i negate component).atom]
  simp [sourceEffect,OpeningHybrid.born,Matrix.add_mul,Matrix.trace_add,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

theorem abort_effect (p : Pos I f n R (C := C)) :
    OpeningHybrid.born ((sourceRead I f n R normal i negate component).effect p.tape p.transcript p.control none)
      p.state.density = (H I f n R normal i p none).toReal := by
  rw [← (sourceRead I f n R normal i negate component).atom, sourceRead_law, PMF.bind_apply]
  rw [tsum_eq_single none]
  · simp [taggedScore]
  · intro o other
    cases o with
    | none => contradiction
    | some _ => simp [taggedScore,PMF.map_apply]
/-- Average the native pullbacks with the receiver's given continuation law.
The source input and its quantum register are fixed before the draw. -/
def mixedEffect (tapes : PMF (Tape (A I f) n)) (t : Transcript) (c : C.Control) : Operator C.memory :=
  ∑ tape, (tapes tape).toReal • sourceEffect I f n R normal i negate component tape t c

theorem mixedEffect_atom (tapes : PMF (Tape (A I f) n)) (t : Transcript) (c : C.Control) (s : State C.memory) :
    CompilerTarget.probability (tapes.bind fun tape =>
      (H I f n R normal i ⟨tape,t,c,s⟩).bind (scoreMask I f n R normal i negate component)) =
      OpeningHybrid.born (mixedEffect I f n R normal i negate component tapes t c) s.density := by
  unfold CompilerTarget.probability mixedEffect
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,OpeningHybrid.born,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro tape _
    change (tapes tape).toReal * CompilerTarget.probability
      ((H I f n R normal i ⟨tape,t,c,s⟩).bind (scoreMask I f n R normal i negate component)) = _
    rw [sourceEffect_atom,born_scale]
    simp [OpeningHybrid.born,Matrix.trace_smul]
  · intro tape _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

section Recorded

open V19PrivateStopping PrefixExecution
variable (D : Recording C) (tape : Tape (A I f) n)

private def forgetRecord (p : Option (Row D)) : Option (Pos I f n R (C := C)) :=
  p.map fun q => ⟨tape,q.transcript,q.control,q.state⟩

private theorem ordinary_forget (j : ℕ) (p : Option (Row D)) :
    (V19OrderedSuffix.ordinary (A I f) n D R tape j p).map (forgetRecord I f n R D tape) =
      (process C (P I f R) n (R.valid n)).advance j (forgetRecord I f n R D tape p) := by
  cases p with
  | none => simp [V19OrderedSuffix.ordinary,forgetRecord,Process.advance,PMF.pure_map]
  | some p =>
    simp only [V19OrderedSuffix.ordinary,PMF.map_comp,forgetRecord,Option.map_some,Process.advance,process]
    apply congrArg (fun read => ((C.send j p.transcript p.control).run p.state).map read)
    funext out
    rcases out with _ | ⟨m,c,s⟩
    · rfl
    · let next := p.transcript ++ [(m,(P I f R).reply n tape p.transcript m)]
      change (if R.valid n next then some (⟨next,c,s,p.memory⟩ : Row D) else none).map
          (fun q => (⟨tape,q.transcript,q.control,q.state⟩ : Pos I f n R (C := C))) =
        (if R.valid n next then some ⟨tape,next,c,s⟩ else none)
      split <;> rfl

theorem interval_forget (j k : ℕ) (p : Option (Row D)) :
    (V19OrderedSuffix.interval (A I f) n D R tape j p k).map (forgetRecord I f n R D tape) =
      V19FirstHitContinuation.suffix (A I f) n R j (forgetRecord I f n R D tape p) k := by
  induction k with
  | zero => simp [V19OrderedSuffix.interval,V19FirstHitContinuation.suffix,PMF.pure_map]
  | succ k ih =>
    rw [V19OrderedSuffix.interval,V19FirstHitContinuation.suffix,PMF.map_bind,← ih,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext row
    exact ordinary_forget I f n R D tape (j+k) row

/-- The ordered recorder's native interval after the source instrument and
the ensuing physical mask emission before the root instrument. -/
def HRecorded (p : Row D) : PMF (Option (Mask C)) :=
  (V19OrderedSuffix.interval (A I f) n D R tape (sourceClock I f n normal i) (some p)
    (maskClock I f n i - sourceClock I f n normal i)).bind (fun r =>
      (match r with
      | none => PMF.pure (none : Option (V19PostMaskCut.Masked C D.Memory))
      | some q => V19PostMaskCut.sendMask (maskClock I f n i) q.transcript (q.control,q.state) q.memory).map
        (Option.map fun (m : V19PostMaskCut.Masked C D.Memory) => ⟨m.transcript,m.packet,m.control,m.state⟩))

theorem H_recorded (p : Row D) :
    H I f n R normal i ⟨tape,p.transcript,p.control,p.state⟩ = HRecorded I f n R normal i D tape p := by
  unfold H HRecorded
  change (V19FirstHitContinuation.suffix (A I f) n R _ (forgetRecord I f n R D tape (some p)) _).bind _ = _
  rw [← interval_forget I f n R D tape,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext row
  cases row with
  | none => simp [sendMask,forgetRecord,PMF.pure_map]
  | some q =>
    simp only [V19PostMaskCut.sendMask,PMF.map_comp]
    apply congrArg (fun read => ((C.send (maskClock I f n i) q.transcript q.control).run q.state).map read)
    funext out
    cases out <;> rfl

theorem recorded_sourceEffect_atom (p : Row D) :
    CompilerTarget.probability ((HRecorded I f n R normal i D tape p).bind (scoreMask I f n R normal i negate component)) =
      OpeningHybrid.born (sourceEffect I f n R normal i negate component tape p.transcript p.control) p.state.density := by
  rw [← H_recorded I f n R normal i D tape p]
  exact sourceEffect_atom I f n R normal i negate component ⟨tape,p.transcript,p.control,p.state⟩

end Recorded

end
end OwfCommit.V19SourceGuessEffect
