import V19OrderedTransfer
import V19ResampledTrial
import CompilerTerminalTests

/-! Physical effects for the coherent-versus-measured guessing game at an
actual post-mask register. -/
namespace OwfCommit.V19GuessEffect

open Matrix CompilerTarget TwoPhaseCommitment NativeSenderOpening ProverInstruments
open PrefixExecution V19PrivateStopping V19KeyInjection V19BranchExecution V19OrderedArrival
open V19NativeTrial (BornRead)
open scoped Classical ENNReal ComplexOrder

noncomputable section

private theorem born_conjugate {d : ℕ} (E U ρ : Operator d) :
    OpeningHybrid.born E (U * ρ * Uᴴ) = OpeningHybrid.born (Uᴴ * E * U) ρ := by
  unfold OpeningHybrid.born
  congr 1
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (E * U) ρ Uᴴ

private def verifyGate (P : BitProtocol) (n : ℕ) (t : OpeningTest) : Operator t.dim :=
  EdgeDephasing.selectionProjector (fun j => P.verify n (t.transcript j) (t.bit j) (t.witness j))

private def beforeGate (P : BitProtocol) (n : ℕ) (t : OpeningTest)
    (bs : List (Fin t.dim → Bool)) (i : Fin bs.length) : Operator t.dim :=
  V19NativeTrial.phaseProduct bs i.val * verifyGate P n t

private def measureGate {d : ℕ} (share : Fin d → Bool) (answer : Bool) : Operator d :=
  EdgeDephasing.selectionProjector (fun j => share j == answer)

private def outputEffect (P : BitProtocol) (n : ℕ) (t : OpeningTest)
    (bs : List (Fin t.dim → Bool)) (i : Fin bs.length) (negate measure : Bool) : Operator t.dim :=
  let V := beforeGate P n t bs i
  let E := OpeningHybrid.effect t negate
  if measure then
    ∑ v : Bool, let T := measureGate (bs.get i) v * V
                Tᴴ * E * T
  else Vᴴ * E * V

private theorem beforeState (P : BitProtocol) (n : ℕ) (t : OpeningTest)
    (bs : List (Fin t.dim → Bool)) (i : Fin bs.length) :
    OpeningHybrid.phaseBefore bs i.val (t.challengeState P n false) =
      beforeGate P n t bs i * t.state * (beforeGate P n t bs i)ᴴ := by
  have verified : t.challengeState P n false =
      EdgeDephasing.selection (fun j => P.verify n (t.transcript j) (t.bit j) (t.witness j)) t.state := by
    ext j k : 1
    simp [OpeningTest.challengeState,EdgeDephasing.selection]
  rw [V19NativeTrial.phaseBefore_eq,verified,EdgeDephasing.selection_eq_conjugation]
  simp only [beforeGate,verifyGate,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem output_atom (P : BitProtocol) (n : ℕ) (t : OpeningTest)
    (bs : List (Fin t.dim → Bool)) (i : Fin bs.length) (negate measure : Bool) :
    ((OpeningHybrid.share t P n bs negate i measure) true).toReal =
      OpeningHybrid.born (outputEffect P n t bs i negate measure) t.state := by
  change OpeningHybrid.probability _ = _
  rw [OpeningHybrid.probability_share]
  cases measure
  · simp only [OpeningHybrid.selectedState, Bool.false_eq_true, ite_false, outputEffect, beforeState]
    exact born_conjugate _ _ _
  · simp only [OpeningHybrid.selectedState, ite_true, beforeState, outputEffect]
    rw [EdgeDephasing.dephase_eq_sum_selection]
    simp only [OpeningHybrid.born,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [EdgeDephasing.selection_eq_conjugation]
    let T := measureGate (bs.get i) v * beforeGate P n t bs i
    have h := born_conjugate (OpeningHybrid.effect t negate) T t.state
    simpa only [T,measureGate,OpeningHybrid.born,Matrix.conjTranspose_mul,Matrix.mul_assoc] using h

section Sender

variable {C : Circuit} (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (negate : Bool) (normal : A.normal n = true) (component : Fin (A.componentsPred n+1))

private abbrev P := R.protocol A.copies.protocol
private abbrev Pos := Position C (P A R) n

private def shareIndex (t : OpeningTest) : Fin (A.copies.honestOpening.shareLabels t n).length :=
  ⟨component.val, by
    rw [HonestOpeningRealization.shareLabels_length]
    change _ < if A.normal n then A.componentsPred n+1 else 1
    rw [ite_eq_left normal]
    exact component.isLt⟩

/-- Acceptance effect of one challenge on just the retained input register. -/
def terminalEffect (tape : Tape A n) (t : Transcript) (c : C.Control) (measure : Bool) : Operator C.memory :=
  let p : Pos A n R := ⟨tape,t,c,C.initial⟩
  let test := localTest C (P A R) n p
  (C.prepare t c).pullback (outputEffect (P A R) n test
    (A.copies.honestOpening.shareLabels test n) (shareIndex A n normal component test) negate measure)

theorem terminal_accept (p : Pos A n R (C := C)) (measure : Bool) :
    ((V19OriginalGap.terminal A n R negate normal component measure (some p)) true).toReal =
      OpeningHybrid.born (terminalEffect (C := C) A n R negate normal component p.tape p.transcript p.control measure)
        p.state.density := by
  let t := localTest C (P A R) n p
  let bs := A.copies.honestOpening.shareLabels t n
  let i := shareIndex A n normal component t
  let E := outputEffect (P A R) n t bs i negate measure
  have h := output_atom (P A R) n t bs i negate measure
  have trace : OpeningHybrid.born E t.state =
      OpeningHybrid.born ((C.prepare p.transcript p.control).pullback E) p.state.density :=
    congrArg Complex.re ((C.prepare p.transcript p.control).trace_dual E p.state.density)
  exact h.trans trace

private theorem other_atom (q : PMF Bool) : (q false).toReal = 1 - (q true).toReal := by
  have sum := q.tsum_coe
  rw [tsum_fintype,Fintype.sum_bool] at sum
  have realSum := congrArg ENNReal.toReal sum
  rw [ENNReal.toReal_add (q.apply_ne_top true) (q.apply_ne_top false),ENNReal.toReal_one] at realSum
  linarith

private theorem one_sub_born {d : ℕ} (E ρ : Operator d) (normalized : ρ.trace = 1) :
    1 - OpeningHybrid.born E ρ = OpeningHybrid.born (1-E) ρ := by
  simp [OpeningHybrid.born,Matrix.sub_mul,Matrix.trace_sub,normalized]

/-- The actual selected-share acceptance test has the native Born law for
both classical outcomes and every conditional sender state. -/
def terminalRead (measure : Bool) : BornRead (C := C) (P := P A R) (n := n) (X := Bool) where
  law p := V19OriginalGap.terminal A n R negate normal component measure (some p)
  effect tape t c answer :=
    let E := terminalEffect A n R negate normal component tape t c measure
    if answer then E else 1-E
  atom p b := by
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      rw [other_atom,terminal_accept,one_sub_born _ _ p.state.normalized]
    · exact terminal_accept A n R negate normal component p measure

theorem terminalRead_run (measure : Bool) (p : Option (Pos A n R (C := C))) :
    (terminalRead (C := C) A n R negate normal component measure).run false p =
      V19OriginalGap.terminal A n R negate normal component measure p := by
  cases p <;> rfl

end Sender

section Mask

variable {C : Circuit} (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (negate : Bool) (normal : A.normal n = true) (component : Fin (A.componentsPred n+1))
  (i : Fin (A.copies.count n))

private abbrev cut := V19PreKeyExecution.boundary A n i
private abbrev offset := cut A n i + 1
private abbrev horizon := (P A R).rounds n

def nativeSuffix (measure : Bool) : BornRead (C := C) (P := P A R) (n := n) (X := Bool) :=
  (terminalRead (C := C) A n R negate normal component measure).beforeSuffix false (R.valid n)
    (offset A n i) (horizon A n R - offset A n i)

private def completed (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory) :
    Option (Pos A n R (C := C)) :=
  reply C (P A R) n (R.valid n) ⟨tape,t,c,s⟩ (some (m,c,s))

def acceptanceAtTape (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory)
    (measure : Bool) : PMF Bool :=
  (nativeSuffix (C := C) A n R negate normal component i measure).run false (completed A n R tape t m c s)

theorem acceptanceAtTape_law (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory)
    (measure : Bool) : acceptanceAtTape A n R negate normal component i tape t m c s measure =
      (V19FirstHitContinuation.suffix A n R (offset A n i) (completed A n R tape t m c s)
        (horizon A n R - offset A n i)).bind (V19OriginalGap.terminal A n R negate normal component measure) := by
  unfold acceptanceAtTape nativeSuffix
  rw [V19NativeTrial.beforeSuffix_run]
  apply congrArg (PMF.bind _)
  funext p
  exact terminalRead_run A n R negate normal component measure p

def acceptanceEffectAtTape (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control)
    (measure : Bool) : Operator C.memory :=
  let next := t ++ [(m,(P A R).reply n tape t m)]
  if R.valid n next then (nativeSuffix (C := C) A n R negate normal component i measure).effect tape next c true
  else 0

theorem acceptanceAtTape_atom (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory)
    (measure : Bool) : (acceptanceAtTape A n R negate normal component i tape t m c s measure true).toReal =
      OpeningHybrid.born (acceptanceEffectAtTape A n R negate normal component i tape t m c measure) s.density := by
  let next := t ++ [(m,(P A R).reply n tape t m)]
  by_cases pass : R.valid n next = true
  · simpa [acceptanceAtTape,completed,reply,exchange,acceptanceEffectAtTape,BornRead.run,next,pass] using
      (nativeSuffix (C := C) A n R negate normal component i measure).atom ⟨tape,next,c,s⟩ true
  · simp [acceptanceAtTape,completed,reply,exchange,acceptanceEffectAtTape,BornRead.run,next,pass,OpeningHybrid.born]

def guessAtTape (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory) : PMF Bool :=
  OpeningHybrid.guessLaw (acceptanceAtTape A n R negate normal component i tape t m c s)

/-- Correct-guess effect for the fair independent coherent or measured
challenge, with the receiver tape fixed. The abort score is one half. -/
def guessEffectAtTape (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) : Operator C.memory :=
  (2 : ℝ)⁻¹ • (1 + acceptanceEffectAtTape A n R negate normal component i tape t m c false -
    acceptanceEffectAtTape A n R negate normal component i tape t m c true)

theorem guessAtTape_atom (tape : Tape A n) (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory) :
    CompilerTarget.probability (guessAtTape A n R negate normal component i tape t m c s) =
      OpeningHybrid.born (guessEffectAtTape A n R negate normal component i tape t m c) s.density := by
  rw [guessAtTape,OpeningHybrid.probability_guessLaw]
  change (1 + (((acceptanceAtTape A n R negate normal component i tape t m c s false) true).toReal -
    ((acceptanceAtTape A n R negate normal component i tape t m c s true) true).toReal)) / 2 = _
  rw [acceptanceAtTape_atom,acceptanceAtTape_atom]
  simp only [guessEffectAtTape,OpeningHybrid.born,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_add,
    Matrix.trace_sub,s.normalized,Complex.add_re,Complex.sub_re,Complex.one_re,Matrix.smul_mul,
    Matrix.trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Mask

section Fair

open V19PublicKey V19FutureTape

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ) (R : PublicStop.Rule)

private abbrev A₁ := V19Grid.schedule I.wire f

variable (negate : Bool) (normal : (A₁ I f).normal n = true) (component : Fin ((A₁ I f).componentsPred n+1))
  (i : Fin ((A₁ I f).copies.count n))

abbrev FreshCoins := Bool × V19ResampledTrial.FutureTape I f n i normal

def receiverTape (z : FreshCoins I f n normal i) : Tape (A₁ I f) n :=
  join (A₁ I f) n i (firstWidth_le I.wire f n normal i) z.1
    (V19ResampledTrial.blankPast I f n i normal) z.2

/-- The live guessing game uses an independent fair native branch, the
fresh receiver tape, and a separate fair coherent/measured challenge. -/
def fairGuess (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory) : PMF Bool :=
  (PMF.uniformOfFintype (FreshCoins I f n normal i)).bind fun z =>
    guessAtTape (A₁ I f) n R negate normal component i (receiverTape I f n normal i z) t m c s

def guessEffect (t : Transcript) (m : Message) (c : C.Control) : Operator C.memory :=
  ∑ z : FreshCoins I f n normal i, (PMF.uniformOfFintype _ z).toReal •
    guessEffectAtTape (A₁ I f) n R negate normal component i (receiverTape I f n normal i z) t m c

private theorem bornAverage {N : ℕ} {Y : Type} [Fintype Y] (ρ : Operator N) (w : Y → ℝ)
    (E : Y → Operator N) : OpeningHybrid.born (∑ y, w y • E y) ρ =
      ∑ y, w y * OpeningHybrid.born (E y) ρ := by
  simp [OpeningHybrid.born,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

private theorem bindAtom {X Y : Type} [Fintype X] (μ : PMF X) (read : X → PMF Y) (x : Y) :
    ((μ.bind read) x).toReal = ∑ z, (μ z).toReal * (read z x).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro z _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem fairGuess_atom (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory) :
    CompilerTarget.probability (fairGuess I f n R negate normal component i t m c s) =
      OpeningHybrid.born (guessEffect I f n R negate normal component i t m c) s.density := by
  unfold CompilerTarget.probability fairGuess guessEffect
  rw [bindAtom,bornAverage]
  apply Finset.sum_congr rfl
  intro z _
  rw [← guessAtTape_atom]
  rfl

theorem guessAtTape_congr (x y : Tape (A₁ I f) n)
    (same : V19PastCoins.SameFuture I.wire f n normal i x y)
    (t : Transcript) (m : Message) (c : C.Control) (s : State C.memory) (late : cut (A₁ I f) n i ≤ t.length) :
    guessAtTape (A₁ I f) n R negate normal component i x t m c s =
      guessAtTape (A₁ I f) n R negate normal component i y t m c s := by
  unfold guessAtTape
  apply congrArg OpeningHybrid.guessLaw
  funext measure
  rw [acceptanceAtTape_law,acceptanceAtTape_law]
  apply V19PastCoins.suffix_eq I.wire f n normal R i x y same
  · have replySame : (P (A₁ I f) R).reply n x t m = (P (A₁ I f) R).reply n y t m :=
      V19PastCoins.reply_eq I.wire f n normal R i x y same t m late
    simp only [completed,reply,exchange,replySame]
    by_cases pass : R.valid n (t ++ [(m,(P (A₁ I f) R).reply n y t m)]) = true
    · simp only [pass,ite_true]
      apply V19PastCoins.Related.live
      simpa using Nat.le_succ_of_le late
    · simp only [pass]
      exact V19PastCoins.Related.abort
  · intro a b ab
    cases ab <;> rfl

end Fair

section RootLoss

variable {C : Circuit} (D : Recording C) (A : Schedule) (n : ℕ) (R : PublicStop.Rule)
  (negate : Bool) (normal : A.normal n = true) (component : Fin (A.componentsPred n+1))
  (i : Fin (A.copies.count n)) (tape : Tape A n)

def acceptOnMask (measure : Bool) : Option (Saved D) → PMF Bool
  | none => PMF.pure false
  | some m => acceptanceAtTape A n R negate normal component i tape m.transcript m.emission.digest
      m.emission.control m.emission.state measure

def guessOnMask (saved : Option (Saved D)) : PMF Bool :=
  OpeningHybrid.guessLaw (fun b => acceptOnMask D A n R negate normal component i tape b saved)

private theorem suffix_abort (j k : ℕ) : V19FirstHitContinuation.suffix (C := C) A n R j none k = PMF.pure none := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [V19FirstHitContinuation.suffix,ih,PMF.pure_bind,Process.advance]

private theorem complete_native (p : Row D) (e : Emission D) :
    V19RecordingTransfer.unfilteredPosition D A n R tape p (some e) =
      completed A n R tape p.transcript e.digest e.control e.state := by
  simp only [V19RecordingTransfer.unfilteredPosition,Option.bind_some,answer,wire,completed,reply,exchange]
  let t := p.transcript ++ [(e.digest,(P A R).reply n tape p.transcript e.digest)]
  change (if R.valid n t then some (⟨t,e.control,e.state,e.memory⟩ : Row D) else none).map
      (fun q => (⟨tape,q.transcript,q.control,q.state⟩ : Pos A n R (C := C))) =
    (if R.valid n t then some (⟨tape,t,e.control,e.state⟩ : Pos A n R (C := C)) else none)
  split <;> rfl

private theorem score_emission (measure : Bool) (p : Row D) (out : Option (Emission D)) :
    (V19FirstHitContinuation.suffix A n R (offset A n i)
      (V19RecordingTransfer.unfilteredPosition D A n R tape p out) (horizon A n R - offset A n i)).bind
      (V19OriginalGap.terminal A n R negate normal component measure) =
    acceptOnMask D A n R negate normal component i tape measure (out.map fun e => ⟨p.transcript,e⟩) := by
  cases out with
  | none => simp only [V19RecordingTransfer.unfilteredPosition,Option.bind_none,suffix_abort,PMF.pure_bind,
      Option.map_none,acceptOnMask,V19OriginalGap.terminal]
  | some e =>
    rw [complete_native D A n R tape p e]
    exact (acceptanceAtTape_law A n R negate normal component i tape p.transcript e.digest e.control e.state measure).symm

def maskStep (recordRoot : Bool) : Option (Row D) → PMF (Option (Saved D))
  | none => PMF.pure none
  | some p => ((if recordRoot then emit else emitBefore) D (cut A n i) p).map
      (Option.map fun e => ⟨p.transcript,e⟩)

private theorem afterSource_mask (measure : Bool) (p : Option (Row D)) :
    V19OrderedTransfer.afterSource D A n R tape (V19OriginalGap.terminal A n R negate normal component measure)
      (horizon A n R) (cut A n i) p =
    (maskStep D A n i false p).bind (acceptOnMask D A n R negate normal component i tape measure) := by
  cases p with
  | none => simp only [V19OrderedTransfer.afterSource,maskStep,PMF.pure_bind,acceptOnMask]
  | some p =>
    simp only [V19OrderedTransfer.afterSource,maskStep,Bool.false_eq_true,ite_false,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    exact score_emission D A n R negate normal component i tape measure p out

private theorem pendingCapture_mask (measure : Bool) (p : Option (Row D)) :
    V19RecordingTransfer.pendingCapture D A n R tape (V19OriginalGap.terminal A n R negate normal component measure)
      (horizon A n R) (cut A n i) p =
    (maskStep D A n i true p).bind (acceptOnMask D A n R negate normal component i tape measure) := by
  cases p with
  | none => simp only [V19RecordingTransfer.pendingCapture,maskStep,PMF.pure_bind,acceptOnMask]
  | some p =>
    simp only [V19RecordingTransfer.pendingCapture,maskStep,ite_true,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    exact score_emission D A n R negate normal component i tape measure p out

variable (choose : Predicate D A n) (active : Active A n)

def maskLaw (recordRoot : Bool) : PMF (Option (Saved D)) :=
  ((pruned D A n R choose tape active).run (cut A n i)).bind (maskStep D A n i recordRoot)

private theorem rootLoss_accept (measure : Bool) :
    V19OrderedTransfer.rootLoss D A n R choose active tape (V19OriginalGap.terminal A n R negate normal component measure)
      (horizon A n R) (cut A n i) =
      CompilerTarget.probability ((maskLaw D A n R i tape choose active false).bind
        (acceptOnMask D A n R negate normal component i tape measure)) -
      CompilerTarget.probability ((maskLaw D A n R i tape choose active true).bind
        (acceptOnMask D A n R negate normal component i tape measure)) := by
  unfold V19OrderedTransfer.rootLoss maskLaw
  rw [PMF.bind_bind,PMF.bind_bind,
    funext (afterSource_mask D A n R negate normal component i tape measure),
    funext (pendingCapture_mask D A n R negate normal component i tape measure)]
  rfl

/-- The signed physical root loss at fixed tape equals the change in actual
correct-guess probability on the two laws of the post-mask register. -/
theorem rootLoss_guess :
    (V19OrderedTransfer.rootLoss D A n R choose active tape (V19OriginalGap.terminal A n R negate normal component false)
      (horizon A n R) (cut A n i) -
    V19OrderedTransfer.rootLoss D A n R choose active tape (V19OriginalGap.terminal A n R negate normal component true)
      (horizon A n R) (cut A n i)) / 2 =
      CompilerTarget.probability ((maskLaw D A n R i tape choose active false).bind (guessOnMask D A n R negate normal component i tape)) -
      CompilerTarget.probability ((maskLaw D A n R i tape choose active true).bind (guessOnMask D A n R negate normal component i tape)) := by
  rw [rootLoss_accept D A n R negate normal component i tape choose active,
    rootLoss_accept D A n R negate normal component i tape choose active]
  unfold guessOnMask
  rw [← OpeningHybrid.guessLaw_mixture,← OpeningHybrid.guessLaw_mixture,OpeningHybrid.guessLaw_difference]
  ring

end RootLoss

section Average

open V19PublicKey V19FutureTape

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ) (R : PublicStop.Rule)
  (negate : Bool) (normal : (A₁ I f).normal n = true) (component : Fin ((A₁ I f).componentsPred n+1))
  (i : Fin ((A₁ I f).copies.count n))
  (choose : Predicate D (A₁ I f) n) (active : Active (A₁ I f) n)

private abbrev Past := V19ResampledTrial.PastTape I f n i normal
private abbrev bound := firstWidth_le I.wire f n normal i
private abbrev empty := blankFuture (A₁ I f) n i (firstWidth I.wire f n normal i)

private def allCoins : Tape (A₁ I f) n ≃ Past I f n normal i × FreshCoins I f n normal i :=
  (coinLayout (A₁ I f) n i).trans ((Equiv.prodCongr (Equiv.refl Bool)
    (splitCoins (A₁ I f) n i (bound I f n normal i))).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))))

private theorem maskLaw_clock (tape : Tape (A₁ I f) n) (recordRoot : Bool) {m : Saved D}
    (live : some m ∈ (maskLaw D (A₁ I f) n R i tape choose active recordRoot).support) :
    m.transcript.length = cut (A₁ I f) n i := by
  obtain ⟨p,past,out⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  cases p with
  | none => simp [maskStep] at out
  | some row =>
    have clock := (V19PendingPrefix.supported D (A₁ I f) n R choose active tape _ past).1
    obtain ⟨emitted,_,got⟩ := (PMF.mem_support_map_iff _ _ _).mp out
    cases emitted with
    | none => cases got
    | some e =>
      obtain rfl := Option.some.inj got
      exact clock

def maskPrior (recordRoot : Bool) : PMF (Option (Saved D)) :=
  (PMF.uniformOfFintype (Past I f n normal i)).bind fun past =>
    maskLaw D (A₁ I f) n R i (join (A₁ I f) n i (bound I f n normal i) false past (empty I f n normal i))
      choose active recordRoot

def fairOnMask (o : Option (Saved D)) : PMF Bool :=
  (PMF.uniformOfFintype (FreshCoins I f n normal i)).bind fun z =>
    guessOnMask D (A₁ I f) n R negate normal component i (receiverTape I f n normal i z) o

theorem fairOnMask_atom (m : Saved D) :
    CompilerTarget.probability (fairOnMask I f D n R negate normal component i (some m)) =
      OpeningHybrid.born (guessEffect I f n R negate normal component i m.transcript m.emission.digest
        m.emission.control) m.emission.state.density :=
  fairGuess_atom I f n R negate normal component i m.transcript m.emission.digest m.emission.control m.emission.state

/-- On either side of the root operation, the actual received row and the
fair guessing continuation have independent past and future tape draws. -/
theorem fairFromMask (recordRoot : Bool) :
    ((PMF.uniformOfFintype (Tape (A₁ I f) n)).bind fun tape =>
      (maskLaw D (A₁ I f) n R i tape choose active recordRoot).bind
        (guessOnMask D (A₁ I f) n R negate normal component i tape)) =
    (maskPrior I f D n R normal i choose active recordRoot).bind (fairOnMask I f D n R negate normal component i) := by
  rw [← PermutationDecoder.map_uniform (allCoins I f n normal i).symm,PMF.bind_map,
    NativeTape.Reader.uniform_pair,PMF.bind_bind]
  unfold maskPrior
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (PMF.uniformOfFintype (Past I f n normal i)))
  funext past
  rw [PMF.bind_map]
  change (PMF.uniformOfFintype (FreshCoins I f n normal i)).bind (fun z =>
    let full := join (A₁ I f) n i (bound I f n normal i) z.1 past z.2
    (maskLaw D (A₁ I f) n R i full choose active recordRoot).bind
      (guessOnMask D (A₁ I f) n R negate normal component i full)) = _
  let blank := join (A₁ I f) n i (bound I f n normal i) false past (empty I f n normal i)
  let μ := maskLaw D (A₁ I f) n R i blank choose active recordRoot
  have same (z : FreshCoins I f n normal i) :
      maskLaw D (A₁ I f) n R i (join (A₁ I f) n i (bound I f n normal i) z.1 past z.2)
        choose active recordRoot = μ := by
    unfold maskLaw
    rw [pending I.wire f D R n i normal choose active z.1 false past z.2 (empty I f n normal i)]
    rfl
  simp only [same]
  rw [PMF.bind_comm]
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext row seen
  unfold fairOnMask
  apply congrArg (PMF.bind (PMF.uniformOfFintype (FreshCoins I f n normal i)))
  funext z
  cases row with
  | none => rfl
  | some m =>
    have clock := maskLaw_clock I f D n R i choose active blank recordRoot seen
    exact guessAtTape_congr I f n R negate normal component i _ _
      (V19ResampledTrial.sameFuture_join I f n i normal z.1 past (V19ResampledTrial.blankPast I f n i normal) z.2)
      m.transcript m.emission.digest m.emission.control m.emission.state clock.ge

theorem averageRootLoss :
    (∑ tape : Tape (A₁ I f) n, (PMF.uniformOfFintype _ tape).toReal *
      ((V19OrderedTransfer.rootLoss D (A₁ I f) n R choose active tape
        (V19OriginalGap.terminal (A₁ I f) n R negate normal component false) (horizon (A₁ I f) n R) (cut (A₁ I f) n i) -
      V19OrderedTransfer.rootLoss D (A₁ I f) n R choose active tape
        (V19OriginalGap.terminal (A₁ I f) n R negate normal component true) (horizon (A₁ I f) n R) (cut (A₁ I f) n i)) / 2)) =
      CompilerTarget.probability ((maskPrior I f D n R normal i choose active false).bind
        (fairOnMask I f D n R negate normal component i)) -
      CompilerTarget.probability ((maskPrior I f D n R normal i choose active true).bind
        (fairOnMask I f D n R negate normal component i)) := by
  simp_rw [rootLoss_guess D (A₁ I f) n R negate normal component i, mul_sub, Finset.sum_sub_distrib]
  rw [← fairFromMask I f D n R negate normal component i choose active false,
    ← fairFromMask I f D n R negate normal component i choose active true]
  simp only [CompilerTarget.probability,bindAtom]

theorem componentRootLoss (j : Fin ((A₁ I f).repetitionsPred n+1)) :
    let i := V19MarkedDecomposition.componentCopies (A₁ I f) n component j
    let R := V19Abort.rule I.wire f
    let active := componentActive (A₁ I f) n component
    V19OrderedTransfer.rootGuessingLossFor I.wire f n component D choose
      (fun b => V19OriginalGap.terminal (A₁ I f) n R negate normal component b) j =
      CompilerTarget.probability ((maskPrior I f D n R normal i choose active false).bind
        (fairOnMask I f D n R negate normal component i)) -
      CompilerTarget.probability ((maskPrior I f D n R normal i choose active true).bind
        (fairOnMask I f D n R negate normal component i)) :=
  averageRootLoss I f D n (V19Abort.rule I.wire f) negate normal component
    (V19MarkedDecomposition.componentCopies (A₁ I f) n component j) choose (componentActive (A₁ I f) n component)

end Average

section Instrument

private def hermitianPart {d : ℕ} (E : Operator d) : Operator d := (2 : ℝ)⁻¹ • (E + Eᴴ)

private theorem hermitian_part {d : ℕ} (E : Operator d) : (hermitianPart E).IsHermitian := by
  change (hermitianPart E)ᴴ = hermitianPart E
  simp [hermitianPart,Matrix.conjTranspose_smul,add_comm]

private theorem trace_adjoint {d : ℕ} (E ρ : Operator d) (h : ρ.IsHermitian) :
    (Eᴴ * ρ).trace = star ((E * ρ).trace) := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,h.eq,Matrix.trace_mul_comm]

private theorem born_part {d : ℕ} (E ρ : Operator d) (h : ρ.IsHermitian) :
    OpeningHybrid.born (hermitianPart E) ρ = OpeningHybrid.born E ρ := by
  simp only [hermitianPart,OpeningHybrid.born,Matrix.smul_mul,Matrix.add_mul,
    Matrix.trace_smul,Matrix.trace_add,trace_adjoint E ρ h,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.star_def,Complex.conj_re,zero_mul,sub_zero]
  ring

private theorem born_smul_state {d : ℕ} (E ρ : Operator d) (a : ℝ) :
    OpeningHybrid.born E (a • ρ) = a * OpeningHybrid.born E ρ := by
  simp [OpeningHybrid.born,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

private theorem positive_of_born {d : ℕ} (E : Operator d) (sym : E.IsHermitian)
    (good : ∀ s : State d, 0 ≤ OpeningHybrid.born E s.density) : E.PosSemidef := by
  have nonnegative (ρ : Operator d) (hρ : ρ.PosSemidef) : 0 ≤ OpeningHybrid.born E ρ := by
    let a := ρ.trace.re
    have real : ρ.trace = (a : ℂ) :=
      Complex.ext (by simp [a]) (by simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm)
    by_cases empty : a = 0
    · have zero := hρ.trace_eq_zero_iff.mp (by rw [real,empty,Complex.ofReal_zero])
      simp [zero,OpeningHybrid.born]
    · have ap : 0 < a := lt_of_le_of_ne (Complex.nonneg_iff.mp hρ.trace_nonneg).1 (Ne.symm empty)
      have unit : (a⁻¹ • ρ).trace = 1 := by
        rw [Matrix.trace_smul,Complex.real_smul,real,← Complex.ofReal_mul,inv_mul_cancel₀ empty,Complex.ofReal_one]
      have tested := good ⟨a⁻¹ • ρ,hρ.smul (inv_nonneg.mpr ap.le),unit⟩
      change 0 ≤ OpeningHybrid.born E (a⁻¹ • ρ) at tested
      have scaled := mul_nonneg ap.le tested
      rw [born_smul_state,← mul_assoc,mul_inv_cancel₀ empty,one_mul] at scaled
      exact scaled
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg sym
  intro x
  let ρ := Matrix.vecMulVec x (star x)
  have hρ : ρ.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have value : star x ⬝ᵥ (E *ᵥ x) = (E * ρ).trace := by
    rw [dotProduct_comm,← Matrix.trace_vecMulVec,← Matrix.mul_vecMulVec]
  rw [value]
  apply Complex.nonneg_iff.mpr
  refine ⟨nonnegative ρ hρ,?_⟩
  have self := trace_adjoint E ρ hρ.1
  rw [sym.eq] at self
  have im := congrArg Complex.im self
  simp only [Complex.star_def,Complex.conj_im] at im
  linarith

open V19PublicKey ClassicalInteraction

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (n : ℕ) (R : PublicStop.Rule)
  (negate : Bool) (normal : (A₁ I f).normal n = true) (component : Fin ((A₁ I f).componentsPred n+1))
  (i : Fin ((A₁ I f).copies.count n))
  (t : Transcript) (m : Message) (c : C.Control)

/-- The correct-guess effect on the post-mask memory for estimation. -/
def binaryEffect : Operator C.memory := hermitianPart (guessEffect I f n R negate normal component i t m c)

theorem binaryEffect_atom (s : State C.memory) :
    CompilerTarget.probability (fairGuess I f n R negate normal component i t m c s) =
      OpeningHybrid.born (binaryEffect I f n R negate normal component i t m c) s.density := by
  rw [fairGuess_atom,binaryEffect,born_part _ _ s.positive.1]

theorem binaryEffect_pos : (binaryEffect I f n R negate normal component i t m c).PosSemidef := by
  apply positive_of_born _ (hermitian_part _)
  intro s
  change 0 ≤ OpeningHybrid.born (binaryEffect I f n R negate normal component i t m c) s.density
  rw [← binaryEffect_atom]
  exact ENNReal.toReal_nonneg

theorem binaryEffect_complement : (1 - binaryEffect I f n R negate normal component i t m c).PosSemidef := by
  apply positive_of_born _ (Matrix.isHermitian_one.sub (hermitian_part _))
  intro s
  change 0 ≤ OpeningHybrid.born (1 - binaryEffect I f n R negate normal component i t m c) s.density
  rw [← one_sub_born _ _ s.normalized,← binaryEffect_atom]
  change 0 ≤ 1 - ((fairGuess I f n R negate normal component i t m c s) true).toReal
  rw [← other_atom]
  exact ENNReal.toReal_nonneg

def guessingInstrument : Instrument Bool C.memory :=
  OpeningHybrid.instrument (binaryEffect I f n R negate normal component i t m c)
    (binaryEffect_pos I f n R negate normal component i t m c)
    (binaryEffect_complement I f n R negate normal component i t m c)

theorem guessingInstrument_law (s : State C.memory) (b : Bool) :
    ((fairGuess I f n R negate normal component i t m c s) b).toReal =
      (∑ j, ((guessingInstrument I f n R negate normal component i t m c).kraus b j * s.density *
         ((guessingInstrument I f n R negate normal component i t m c).kraus b j)ᴴ).trace).re := by
  rw [guessingInstrument,← OpeningHybrid.born_instrument]
  cases b
  · rw [other_atom]
    change 1 - CompilerTarget.probability (fairGuess I f n R negate normal component i t m c s) =
      OpeningHybrid.born (1 - binaryEffect I f n R negate normal component i t m c) s.density
    rw [binaryEffect_atom,one_sub_born _ _ s.normalized]
  · exact binaryEffect_atom I f n R negate normal component i t m c s

end Instrument

end
end OwfCommit.V19GuessEffect
