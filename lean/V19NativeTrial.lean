import V19OrderedFresh

/-! Born effects for the native forced continuation. The reflected terminal
read is compiled from its actual preparation, share projections and reflection. -/
namespace OwfCommit.V19NativeTrial

open Matrix CompilerTarget TwoPhaseCommitment NativeSenderOpening ProverInstruments PrefixExecution
open V19PrivateStopping V19BranchExecution V19KeyInjection V19PublicKey V19RecordedRun
open scoped Classical ENNReal

noncomputable section

/-- The product of the phase gates strictly preceding the selected share. -/
def phaseProduct {d : ℕ} : List (Fin d → Bool) → ℕ → Operator d
  | b :: bs, j+1 => phaseProduct bs j * XorHybrid.bitPhaseMatrix b
  | _, _ => 1

theorem phaseBefore_eq {d : ℕ} (bs : List (Fin d → Bool)) (j : ℕ) (ρ : Operator d) :
    OpeningHybrid.phaseBefore bs j ρ = phaseProduct bs j * ρ * (phaseProduct bs j)ᴴ := by
  induction bs generalizing j ρ with
  | nil => simp [OpeningHybrid.phaseBefore,phaseProduct]
  | cons b bs ih =>
    cases j with
    | zero => simp [OpeningHybrid.phaseBefore,phaseProduct]
    | succ j =>
      rw [OpeningHybrid.phaseBefore,ih,XorHybrid.phaseFlip_eq_conjugation,phaseProduct]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

section Terminal

open V19SecondReadout

variable {A : Schedule} {R : PublicStop.Rule} {n : ℕ} {i : Fin (A.copies.count n)}
  {test : OpeningTest} (row : Row A R n i test) (G : V19PhysicalReadout.Dilation test.dim)

/-- The rectangular operator for a successful oppositely opened share.
The verified state and the preceding phases are part of the same product. -/
def terminalGate (b : Bool) : Matrix (Fin (Row.space G)) (Fin test.dim) ℂ :=
  row.transitionGate G b * G.init *
    phaseProduct (A.copies.honestOpening.shareLabels test n) row.shareIndex.val *
    EdgeDephasing.selectionProjector row.accepted

theorem output_eq (b : Bool) :
    row.output G b = terminalGate row G b * test.state * (terminalGate row G b)ᴴ := by
  have verified : test.challengeState (R.protocol A.copies.protocol) n false =
      EdgeDephasing.selection row.accepted test.state := by
    ext a c : 1
    simp [OpeningTest.challengeState, EdgeDephasing.selection, Row.accepted, row.transcript_eq]
  simp only [Row.output, Row.prepared, V19PhysicalReadout.Dilation.prepare, Row.selected,
    OpeningHybrid.selectedState, Bool.false_eq_true, ↓reduceIte, verified, phaseBefore_eq,
    EdgeDephasing.selection_eq_conjugation, terminalGate, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The sum of the two native reflection effects on the opening output. -/
def terminalEffect : Operator test.dim := ∑ b : Bool, (terminalGate row G b)ᴴ * terminalGate row G b

theorem transitionMass_eq :
    row.transitionMass G = OpeningHybrid.born (terminalEffect row G) test.state := by
  simp only [Row.transitionMass, terminalEffect, OpeningHybrid.born, Matrix.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [output_eq, Matrix.trace_mul_cycle]

end Terminal

def wordEffect {d : ℕ} {Y : Type} (word : Option Y) (E : Operator d) (x : Option Y) : Operator d :=
  match word with
  | none => if x = none then 1 else 0
  | some w => (if x = some w then E else 0) + (if x = none then 1-E else 0)

private theorem wordEffect_atom {d : ℕ} {Y : Type} (μ : PMF Bool)
    (word : Option Y) (E ρ : Operator d) (normalized : ρ.trace = 1)
    (read : (μ true).toReal = OpeningHybrid.born E ρ) (x : Option Y) :
    ((μ.map (fun b => if b then word else none)) x).toReal =
      OpeningHybrid.born (wordEffect word E x) ρ := by
  have total := μ.tsum_coe
  rw [tsum_fintype,Fintype.sum_bool] at total
  have totalReal := congrArg ENNReal.toReal total
  rw [ENNReal.toReal_add (μ.apply_ne_top true) (μ.apply_ne_top false),ENNReal.toReal_one,read] at totalReal
  have rest : (μ false).toReal = 1 - OpeningHybrid.born E ρ := by linarith
  rw [PMF.map_apply,tsum_fintype,Fintype.sum_bool]
  cases word with
  | none =>
    cases x
    · simpa [wordEffect,OpeningHybrid.born,normalized] using congrArg ENNReal.toReal total
    · simp [wordEffect,OpeningHybrid.born]
  | some y =>
    cases x with
    | none =>
      simpa [wordEffect,OpeningHybrid.born,Matrix.sub_mul,Matrix.trace_sub,normalized] using rest
    | some w =>
      by_cases eq : w = y
      · subst w
        simpa [wordEffect] using read
      · simp [wordEffect,OpeningHybrid.born,eq]

section Word

open V19SecondReadout

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {K : V19Grid.KeyWire F} {f : FunctionFamily d}
  {R : PublicStop.Rule} {n : ℕ} {i : Fin ((V19Grid.schedule K f).copies.count n)}
  {test : OpeningTest} (row : Row (V19Grid.schedule K f) R n i test)
  (G : V19PhysicalReadout.Dilation test.dim) (positive : 1 ≤ n)
  (fresh : Bits (F.width n) → Bool)

theorem fresh_word_map :
    (V19SenderUnlisted.wordLaw row G positive).map (Option.filter fresh) =
      ((row.response G).map Option.isSome).map
        (fun b => if b then (V19UnlistedOpening.publicWord row positive).filter fresh else none) := by
  simp only [V19SenderUnlisted.wordLaw,PMF.map_comp]
  congr 1
  funext out
  cases out <;> rfl

/-- Full word distribution including abort, with no renormalization after
screening against the captured list. -/
theorem fresh_word_atom (x : Option (Bits (F.width n))) (normalized : test.state.trace = 1) :
    (((V19SenderUnlisted.wordLaw row G positive).map (Option.filter fresh)) x).toReal =
      OpeningHybrid.born
        (wordEffect ((V19UnlistedOpening.publicWord row positive).filter fresh) (terminalEffect row G) x)
        test.state := by
  rw [fresh_word_map]
  apply wordEffect_atom _ _ _ _ normalized
  rw [row.response_success G, transitionMass_eq]

end Word

section Continuation

variable {C : Circuit} {P : BitProtocol} {n : ℕ} {X : Type} (abort : X)

/-- An outcome effect may depend on all classical sender and receiver data,
but it must describe the read for every density on the retained register. -/
structure BornRead where
  law : Position C P n → PMF X
  effect : Bits (P.receiverCoins n) → Transcript → C.Control → X → Operator C.memory
  atom : ∀ p x, (law p x).toReal = OpeningHybrid.born (effect p.tape p.transcript p.control x) p.state.density

def BornRead.run (B : BornRead (C := C) (P := P) (n := n) (X := X)) : Option (Position C P n) → PMF X
  | none => PMF.pure abort
  | some p => B.law p

private theorem born_weight {d : ℕ} (E ρ : Operator d) (p : ℝ) :
    p * OpeningHybrid.born E ρ = OpeningHybrid.born E (p • ρ) := by
  simp [OpeningHybrid.born, Matrix.trace_smul, Complex.real_smul, Complex.mul_re]

private theorem born_sum {d : ℕ} {Y : Type} [Fintype Y] (E : Y → Operator d) (ρ : Operator d) :
    OpeningHybrid.born (∑ y, E y) ρ = ∑ y, OpeningHybrid.born (E y) ρ := by
  simp only [OpeningHybrid.born, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

private theorem born_branch {d : ℕ} {Control : Type} (I : Action Control d) (s : State d)
    (o : Fin I.outcomes) (E : Operator d) :
    OpeningHybrid.born E (I.branch s o) =
      OpeningHybrid.born (∑ k, (I.instrument.kraus o k)ᴴ * E * I.instrument.kraus o k) s.density := by
  simp only [OpeningHybrid.born, Action.branch, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle
    (E * I.instrument.kraus o k) s.density (I.instrument.kraus o k)ᴴ

variable (C P n) (live : Transcript → Bool)

private def destination (tape : Bits (P.receiverCoins n)) (t : Transcript)
    (m : Option (Message × C.Control)) : Option (Transcript × C.Control) :=
  m.bind fun (m,c) =>
    let next := t ++ [(m,P.reply n tape t m)]
    if live next then some (next,c) else none

variable {C P n}

private def outcomeEffect (B : BornRead (C := C) (P := P) (n := n) (X := X))
    (tape : Bits (P.receiverCoins n)) (dest : Option (Transcript × C.Control)) (x : X) : Operator C.memory :=
  match dest with
  | none => if x = abort then 1 else 0
  | some (t,c) => B.effect tape t c x

private theorem outcome_atom (B : BornRead (C := C) (P := P) (n := n) (X := X))
    (p : Position C P n) (j : ℕ) (o : Fin (C.send j p.transcript p.control).outcomes) (x : X) :
    ((B.run abort (reply C P n live p (report C P n p j o))) x).toReal =
      OpeningHybrid.born (outcomeEffect abort B p.tape
        (destination C P n live p.tape p.transcript ((C.send j p.transcript p.control).report o)) x)
        ((C.send j p.transcript p.control).posterior p.state o).density := by
  have aborted (s : State C.memory) : ((PMF.pure abort) x).toReal =
      OpeningHybrid.born (if x = abort then 1 else 0) s.density := by
    by_cases eq : x = abort <;> simp [PMF.pure_apply, eq, OpeningHybrid.born, s.normalized]
  cases found : (C.send j p.transcript p.control).report o with
  | none => simpa [report,found,reply,BornRead.run,destination,outcomeEffect] using
      aborted ((C.send j p.transcript p.control).posterior p.state o)
  | some mc =>
    rcases mc with ⟨m,c⟩
    by_cases pass : live (exchange C P n p m) = true
    · simp only [exchange] at pass
      simpa [report,found,reply,BornRead.run,destination,outcomeEffect,exchange,pass] using
        B.atom ⟨p.tape,exchange C P n p m,c,(C.send j p.transcript p.control).posterior p.state o⟩ x
    · simp only [exchange] at pass
      simpa [report,found,reply,BornRead.run,destination,outcomeEffect,exchange,pass] using
        aborted ((C.send j p.transcript p.control).posterior p.state o)

/-- Compile an actual sender exchange by pulling back along each native
Kraus branch. The public check routes rejected branches to abort. -/
def BornRead.before (B : BornRead (C := C) (P := P) (n := n) (X := X)) (j : ℕ) :
    BornRead (C := C) (P := P) (n := n) (X := X) where
  law p := ((process C P n live).step j p).bind (B.run abort)
  effect tape t c x :=
    let I := C.send j t c
    ∑ o, ∑ k, (I.instrument.kraus o k)ᴴ *
      outcomeEffect abort B tape (destination C P n live tape t (I.report o)) x * I.instrument.kraus o k
  atom p x := by
    rw [step_outcomes, PMF.bind_map, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · rw [born_sum]
      apply Finset.sum_congr rfl
      intro o _
      simp only [Function.comp_apply, ENNReal.toReal_mul]
      rw [outcome_atom abort live B, born_weight, Action.weighted_posterior, born_branch]
    · intro o _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem BornRead.before_run (B : BornRead (C := C) (P := P) (n := n) (X := X)) (j : ℕ)
    (p : Option (Position C P n)) :
    (B.before abort live j).run abort p =
      ((process C P n live).advance j p).bind (B.run abort) := by
  cases p <;> simp [BornRead.run, BornRead.before, Process.advance, PMF.pure_bind]

def BornRead.beforeSuffix (offset : ℕ) : ℕ → BornRead (C := C) (P := P) (n := n) (X := X) →
    BornRead (C := C) (P := P) (n := n) (X := X)
  | 0, B => B
  | len+1, B => beforeSuffix offset len (B.before abort live (offset+len))

end Continuation

theorem beforeSuffix_run {C : Circuit} (A : Schedule) (R : PublicStop.Rule) (n : ℕ)
    {X : Type} (abort : X) (offset len : ℕ)
    (B : BornRead (C := C) (P := R.protocol A.copies.protocol) (n := n) (X := X))
    (p : Option (Position C (R.protocol A.copies.protocol) n)) :
    (B.beforeSuffix abort (R.valid n) offset len).run abort p =
      (V19FirstHitContinuation.suffix A n R offset p len).bind (B.run abort) := by
  induction len generalizing B with
  | zero => simp [BornRead.beforeSuffix, V19FirstHitContinuation.suffix, PMF.pure_bind]
  | succ len ih =>
    rw [BornRead.beforeSuffix, ih, V19FirstHitContinuation.suffix, PMF.bind_bind]
    congr 1
    funext next
    exact BornRead.before_run abort (R.valid n) B _ _

section Native

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
variable (i : Fin ((A I f).copies.count n)) (L : V19InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n) {W : ℕ} (saved : Slots F n W)

private def isFresh (word : Bits (F.width n)) : Bool :=
  decide (word ∉ V19RecordedSecond.savedWords n saved)

/-- The effect is computed only from the tape, transcript and control. The
initial state here supplies the type of the local opening test. Its density
does not enter the acceptance predicates, native gates, or word label. -/
def freshTerminalEffect (tape : Tape (A I f) n) (t : Transcript) (c : C.Control)
    (x : Option (Bits (F.width n))) : Operator C.memory :=
  let p : Position C (P I f R) n := ⟨tape,t,c,C.initial⟩
  match V19SecondReadout.parse (A I f) R C n i p with
  | none => wordEffect none 0 x
  | some row =>
    let physical := V19InstrumentReflection.ofUnitary C (P I f R) n p negate (L.implement t c) (L.initialized t c)
    (C.prepare t c).pullback
      (wordEffect ((V19UnlistedOpening.publicWord row positive).filter (isFresh n saved))
        (terminalEffect row physical.gates) x)

theorem parse_missing (p : Position C (P I f R) n) (normal : (A I f).normal n = true)
    (header : ((A I f).setup n).parseHeader (r₁ := (A I f).firstRounds n)
      ((A I f).copies.readCopy n p.transcript i) = none) :
    V19SecondReadout.parse (A I f) R C n i p = none := by
  simp only [V19SecondReadout.parse,dite_eq_left normal]
  split
  · rfl
  · rename_i head found
    rw [header] at found
    contradiction

theorem parse_present (p : Position C (P I f R) n) (normal : (A I f).normal n = true)
    (head : CopySetup.Header ((A I f).inputPred n) ((A I f).setup n).keyWidth)
    (header : ((A I f).setup n).parseHeader (r₁ := (A I f).firstRounds n)
      ((A I f).copies.readCopy n p.transcript i) = some head) :
    V19SecondReadout.parse (A I f) R C n i p = if second : head.second = true then
      some ⟨p.transcript,fun _ => rfl,normal,head,header,second⟩ else none := by
  simp only [V19SecondReadout.parse,dite_eq_left normal]
  split
  · rename_i missing
    rw [header] at missing
    contradiction
  · rename_i got found
    have same := Option.some.inj (found.symm.trans header)
    subst got
    rfl

set_option maxHeartbeats 1200000 in
theorem freshTerminal_atom (p : Position C (P I f R) n) (x : Option (Bits (F.width n))) :
    ((V19ForcedCertificate.freshRead I f C R n i L negate positive saved (some p)) x).toReal =
      OpeningHybrid.born (freshTerminalEffect I f C R n i L negate positive saved p.tape p.transcript p.control x)
        p.state.density := by
  have aborted (p : Position C (P I f R) n) : ((PMF.pure (none : Option (Bits (F.width n)))) x).toReal =
      OpeningHybrid.born (wordEffect none 0 x) p.state.density := by
    cases x <;> simp [wordEffect, PMF.pure_apply, OpeningHybrid.born,p.state.normalized]
  rcases p with ⟨tape,t,c,s⟩
  let p : Position C (P I f R) n := ⟨tape,t,c,s⟩
  let q : Position C (P I f R) n := ⟨tape,t,c,C.initial⟩
  unfold V19ForcedCertificate.freshRead V19ForcedCertificate.reflectedWords freshTerminalEffect
  dsimp only
  by_cases normal : (A I f).normal n = true
  · cases header : ((A I f).setup n).parseHeader (r₁ := (A I f).firstRounds n)
        ((A I f).copies.readCopy n t i) with
    | none =>
      erw [parse_missing I f C R n i p normal header, parse_missing I f C R n i q normal header]
      simpa only [PMF.pure_map,Option.filter] using aborted p
    | some head =>
      erw [parse_present I f C R n i p normal head header, parse_present I f C R n i q normal head header]
      by_cases second : head.second = true
      · let row : V19SecondReadout.Row (A I f) R n i (localTest C (P I f R) n p) :=
          ⟨t,fun _ => rfl,normal,head,header,second⟩
        let physical := V19InstrumentReflection.ofUnitary C (P I f R) n p negate (L.implement t c) (L.initialized t c)
        have normalized : (localTest C (P I f R) n p).state.trace = 1 :=
          ((C.prepare t c).trace_apply s.density).trans s.normalized
        have h := fresh_word_atom row physical.gates positive (isFresh n saved) x normalized
        have dual (E : Operator (localTest C (P I f R) n p).dim) :
            OpeningHybrid.born E (localTest C (P I f R) n p).state =
            OpeningHybrid.born ((C.prepare t c).pullback E) s.density :=
          congrArg Complex.re ((C.prepare t c).trace_dual E s.density)
        rw [dual] at h
        simp only [dite_eq_left second]
        exact h
      · simp only [dite_eq_right second,PMF.pure_map,Option.filter]
        exact aborted p
  · simp only [V19SecondReadout.parse,dite_eq_right normal,PMF.pure_map,Option.filter]
    exact aborted p

def freshTerminal : BornRead (C := C) (P := P I f R) (n := n) (X := Option (Bits (F.width n))) where
  law p := V19ForcedCertificate.freshRead I f C R n i L negate positive saved (some p)
  effect := freshTerminalEffect I f C R n i L negate positive saved
  atom := freshTerminal_atom I f C R n i L negate positive saved

theorem freshTerminal_run (p : Option (Position C (P I f R) n)) :
    (freshTerminal I f C R n i L negate positive saved).run none p =
      V19ForcedCertificate.freshRead I f C R n i L negate positive saved p := by
  cases p with
  | none => simp only [BornRead.run, V19ForcedCertificate.freshRead,
      V19ForcedCertificate.reflectedWords,PMF.pure_map,Option.filter]
  | some p => rfl

end Native

section Mask

open V19OrderedArrival (Saved complete)

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
variable (i : Fin ((A I f).copies.count n)) (L : V19InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n) {W : ℕ}

private abbrev digest := answerAt (A I f) n i
private abbrev tailStart := digest I f n i + 1
private abbrev tailLen := (P I f R).rounds n - tailStart I f n i

/-- Actual digest exchange followed by the original native suffix, ending in
the reflected word read. Each public abort is retained. -/
def afterKey (saved : Slots F n W) : BornRead (C := C) (P := P I f R) (n := n) (X := Option (Bits (F.width n))) :=
  let terminal := freshTerminal I f C R n i L negate positive saved
  let suffix := terminal.beforeSuffix none (R.valid n) (tailStart I f n i) (tailLen I f R n i)
  suffix.before none (R.valid n) (digest I f n i)

/-- The receiver answers a fixed emitted mask before the first quantum gate
of the trial. Its reply is pure classical routing of the outcome effects. -/
def postMaskEffect (saved : Slots F n W) (tape : Tape (A I f) n) (t : Transcript) (mask : Message)
    (c : C.Control) (x : Option (Bits (F.width n))) : Operator C.memory :=
  outcomeEffect none (afterKey I f R n i L negate positive saved) tape
    (destination C (P I f R) n (R.valid n) tape t (some (mask,c))) x

private theorem digestStep (tape : Tape (A I f) n) (p : Row D)
    (idle : emit D (digest I f n i) p = ((C.send (digest I f n i) p.transcript p.control).run p.state).map
      (Option.map fun (m,c,s) => ⟨m,c,s,p.memory⟩)) :
    (emit D (digest I f n i) p).map (V19RecordingTransfer.unfilteredPosition D (A I f) n R tape p) =
      (process C (P I f R) n (R.valid n)).step (digest I f n i) ⟨tape,p.transcript,p.control,p.state⟩ := by
  rw [idle, PMF.map_comp]
  change PMF.map _ _ = PMF.map _ _
  congr 1
  funext out
  rcases out with _ | ⟨m,c,s⟩
  · rfl
  · by_cases valid : R.valid n (p.transcript ++ [(m,(P I f R).reply n tape p.transcript m)]) = true <;>
      simp only [Function.comp_apply, Option.map_some, V19RecordingTransfer.unfilteredPosition, Option.bind_some,
        wire, answer, reply, exchange, valid, ite_true, Bool.false_eq_true, ite_false, Option.map_none]

private theorem physicalRead_eq (tape : Tape (A I f) n) (m : Saved D)
    (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m) =
      (afterKey I f R n i L negate positive (slots m.emission.memory i)).run none
        ((complete D (A I f) n R tape (some m)).map fun p => ⟨tape,p.transcript,p.control,p.state⟩) := by
  rw [V19OrderedFresh.physicalRead, V19OrderedFresh.unfilteredTerminal]
  cases accepted : complete D (A I f) n R tape (some m) with
  | none => simp [BornRead.run, PMF.pure_bind, V19ForcedCertificate.freshRead,
      V19ForcedCertificate.reflectedWords, PMF.pure_map, Option.filter]
  | some p =>
    simp only [Option.map_some,afterKey,BornRead.run, BornRead.before, Option.elim_some]
    rw [PMF.bind_bind, ← digestStep I f D R n i tape p (idle p), PMF.bind_map]
    congr 1
    funext out
    rw [Function.comp_apply, beforeSuffix_run (A I f) R n]
    congr 1
    funext final
    exact (freshTerminal_run I f C R n i L negate positive (slots m.emission.memory i) final).symm

/-- Exact effects for every outcome of a fixed physical post-mask trial,
including the abort atom. The hypothesis only specifies the native digest
emitter, as guaranteed by the ordered recorder's schedule. -/
theorem postMask_atom (tape : Tape (A I f) n) (m : Saved D)
    (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) (x : Option (Bits (F.width n))) :
    ((V19OrderedFresh.physicalRead I f D R n i slots L negate positive tape (some m)) x).toReal =
      OpeningHybrid.born (postMaskEffect I f R n i L negate positive (slots m.emission.memory i)
        tape m.transcript m.emission.digest m.emission.control x) m.emission.state.density := by
  rw [physicalRead_eq I f D R n i L negate positive tape m slots idle]
  let t := m.transcript ++ [(m.emission.digest,(P I f R).reply n tape m.transcript m.emission.digest)]
  by_cases pass : R.valid n t = true
  · simpa [complete, answer, wire, t, pass, postMaskEffect, destination, outcomeEffect, BornRead.run] using
      (afterKey I f R n i L negate positive (slots m.emission.memory i)).atom
        ⟨tape,t,m.emission.control,m.emission.state⟩ x
  · by_cases same : x = none <;>
      simp [complete, answer, wire, t, pass, postMaskEffect, destination, outcomeEffect, BornRead.run,
        PMF.pure_apply,same,OpeningHybrid.born,m.emission.state.normalized]

end Mask

section Ordered

open ClassicalInteraction RecorderInstrument V19OrderedRecorder V19OrderedArrival

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ) {W : ℕ} [NeZero W]
  {U Y Ω E B : Type} [Fintype Y] [Fintype Ω] [Fintype E] [Fintype B]
  (clock : SourceClock (A I f) n) (active : Active (A I f) n)
  (initial : Fin ((A I f).copies.count n) → U)
  (source : Fin ((A I f).copies.count n) → Transcript → C.Control → Instrument Y C.memory)
  (save : Fin ((A I f).copies.count n) → Y → U)
  (root : Fin ((A I f).copies.count n) → Transcript → Message → C.Control → U → Plan Ω E B C.memory)
  (decode : B → Option (Bits (F.width n)))
  (i : Fin ((A I f).copies.count n)) (L : V19InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

private abbrev ordered := recording (F := F) (A I f) n (W := W) clock active initial source save root decode

theorem ordered_postMask_atom (tape : Tape (A I f) n)
    (m : Saved (ordered I f C n clock active initial source save root decode (W := W)))
    (x : Option (Bits (F.width n))) :
    ((V19OrderedFresh.physicalRead I f (ordered I f C n clock active initial source save root decode)
      R n i Memory.lists L negate positive tape (some m)) x).toReal =
      OpeningHybrid.born (postMaskEffect I f R n i L negate positive (m.emission.memory.lists i)
        tape m.transcript m.emission.digest m.emission.control x) m.emission.state.density := by
  apply postMask_atom
  exact emit_at_digest (A I f) n clock active initial source save root decode i

end Ordered

end
end OwfCommit.V19NativeTrial
