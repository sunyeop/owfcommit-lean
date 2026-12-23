import V19SecondAckAccepted
import V19SecondTerminalCut
import V19SecondAllSupport

/-! Bound the public threshold-failure mass in the actual reflected lookahead. -/
namespace OwfCommit.V19SecondPhysicalMiss

open NativeSenderOpening ProverInstruments RecorderInstrument V19RecorderInstrument
open TwoPhaseCommitment V19PrivateStopping V19PublicKey V19OrderedArrival V19ResampledTrial
open V19CausalIH V19SecondTerminalMass
open scoped Classical ENNReal

open private OwfCommit.V19SecondTerminalMass.bind_mass OwfCommit.V19SecondTerminalMass.bind_mass_le from V19SecondTerminalMass
open private OwfCommit.V19SubtreeTupleLaw.expect_mono_support from V19SubtreeTupleLaw

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev R := V19Abort.rule I.wire f
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)

private abbrev cap := V19SecondRootCount.rate I.wire f n normal i
private abbrev slack := V19SourceExtraction.heavySlack n
private abbrev event := V19SecondPublicEvent.event I f n normal i (slack n)
private abbrev preKey := V19PreKeyExecution.boundary (A I f) n i
private abbrev afterAck := V19SecondAckPrefix.secondStart I.wire f n i

private theorem keyTape_branch (key : Index.Keys F n) (second : SecondTape I f n i normal)
    (later : LaterTape I f n i) :
    ((A I f).setup n).branch ((A I f).copies.receiverTape n (keyTape I f n i normal key second later) i) = true :=
  (V19FutureTape.join_selected (A I f) n i (V19FutureTape.firstWidth_le I.wire f n normal i) true
    (blankPast I f n i normal) ((V19KeyInjection.send I f n key,second),later)).2.1

private theorem interval_none (tape : V19KeyInjection.Tape (A I f) n) (j k : ℕ) :
    V19OrderedSuffix.interval (A I f) n D (R I f) tape j none k = PMF.pure none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [V19OrderedSuffix.interval,ih,V19OrderedSuffix.ordinary]

private abbrev rowEvent : Option (Row D) → Bool :=
  fun o => o.elim false (fun p => decide (event I f n i normal p.transcript))

private abbrev toMask (key : Index.Keys F n) (later : LaterTape I f n i)
    (second : SecondTape I f n i normal) (p : Option (Row D)) :=
  V19OrderedSuffix.interval (A I f) n D (R I f) (keyTape I f n i normal key second later)
    (afterAck I f n i) p ((A I f).secondRounds n)

private theorem saved_clock (m : Saved D) (clock : m.transcript.length = preKey I f n i)
    (x : Saved D) (eq : some m = some x) : x.transcript.length = preKey I f n i := by
  obtain rfl := Option.some.inj eq
  exact clock

private theorem average_at_ack (key : Index.Keys F n) (later : LaterTape I f n i)
    (m : Saved D) (clock : m.transcript.length = preKey I f n i) :
    mass ((PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
      (V19SecondAckPrefix.acknowledge I f D (R I f) n i (keyTape I f n i normal key second later) (some m)).bind
        (toMask I f D n i normal key later second)) (rowEvent I f D n i normal) ≤ cap I f n i normal := by
  have atClock := saved_clock I f D n i m clock
  rw [V19SecondAckPrefix.delay_second I f D (R I f) n i normal key later (some m) atClock,
    OwfCommit.V19SecondTerminalMass.bind_mass]
  let μ := V19SecondAckPrefix.acknowledge I f D (R I f) n i
    (keyTape I f n i normal key (fun _ => false) later) (some m)
  have step (o) (known : o ∈ μ.support) :
      mass ((PMF.uniformOfFintype (SecondTape I f n i normal)).bind
        (fun second => toMask I f D n i normal key later second o)) (rowEvent I f D n i normal) ≤
      cap I f n i normal := by
    rcases o with _ | p
    · simp [toMask,interval_none,PMF.bind_const,mass,PMF.pure_map,rowEvent]
    · have time := V19SecondAckPrefix.acknowledge_clock I f D (R I f) n i atClock known
      have ack := V19SecondAckAccepted.acknowledged_of_forced I f D n i normal atClock
        (keyTape_branch I f n i normal key (fun _ => false) later) known
      exact V19SecondAllSupport.event_at_ack I f n normal i D key later p time ack
  exact (OwfCommit.V19SubtreeTupleLaw.expect_mono_support μ step).trans_eq (expect_const μ _)

private theorem fresh_event_le (m : Saved D) (clock : m.transcript.length = preKey I f n i) :
    mass (freshTerminal I f D (R I f) n i normal m)
      (terminalTest I f (C := C) (R I f) n (fun t => decide (event I f n i normal t))) ≤ cap I f n i normal := by
  let first := Index.keys F n
  let seconds := PMF.uniformOfFintype (SecondTape I f n i normal)
  let after := PMF.uniformOfFintype (LaterTape I f n i)
  let toCut := fun key second later => V19SecondTerminalCut.cutLaw I f D (R I f) n i
    (keyTape I f n i normal key second later) (some m)
  have cutBound : mass (freshTerminal I f D (R I f) n i normal m)
      (terminalTest I f (C := C) (R I f) n (fun t => decide (event I f n i normal t))) ≤
      mass (first.bind fun key => seconds.bind fun second => after.bind (toCut key second)) (rowEvent I f D n i normal) := by
    unfold freshTerminal
    apply OwfCommit.V19SecondTerminalMass.bind_mass_le
    intro key
    apply OwfCommit.V19SecondTerminalMass.bind_mass_le
    intro second
    apply OwfCommit.V19SecondTerminalMass.bind_mass_le
    intro later
    exact V19SecondTerminalCut.mass_le I f D (R I f) n i normal
      (keyTape I f n i normal key second later) (some m) (slack n) (saved_clock I f D n i m clock)
  refine cutBound.trans ?_
  rw [OwfCommit.V19SecondTerminalMass.bind_mass]
  apply expect_le_const
  intro key
  rw [PMF.bind_comm seconds after, OwfCommit.V19SecondTerminalMass.bind_mass]
  apply expect_le_const
  intro later
  exact average_at_ack I f D n i normal key later m clock

section Lookahead

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
  (plan : Plan Ω E (Bits (F.width n)) C.memory)
  (t : Transcript) (mask : Message) (control : C.Control) (memory : D.Memory) (ρ : State C.memory)

local notation "trial" => V19LookaheadWitness.experiment I f D (R I f) n i normal L negate positive W
  plan t mask control memory ρ
local notation "rawTerminal" => beforeRead I f D (R I f) n i normal W plan t mask control memory ρ
private abbrev failure := V19SourceMiss.thresholdFailure I f (C := C) (R I f) n i normal positive
  (V19MaskCandidates.heavyLeaf I.wire f n normal i (slack n))

private theorem cover_event :
    ((trial).map (fun z => decide (failure I f n i normal positive z.2))) true ≤
      ((trial).map (fun z => decide (∃ q, z.2 = some q ∧ event I f n i normal q.transcript))) true := by
  rw [← expect_indicator,← expect_indicator]
  apply OwfCommit.V19SubtreeTupleLaw.expect_mono_support
  rintro ⟨z,out⟩ live
  by_cases tested : failure I f n i normal positive out
  · have hasReport := tested
    obtain ⟨q,rfl,_⟩ := hasReport
    have reached := V19SecondPublicEvent.lookahead_atMask I f n normal i (slack n) D L negate positive W
      plan t mask control memory ρ live tested
    have eventNow : event I f n i normal q.transcript :=
      (V19SecondPublicEvent.event_atMask I f n normal i (slack n) q.transcript).mp reached.2
    simp [tested,eventNow]
  · simp [tested]

private theorem beforeRead_event_le (clock : t.length = preKey I f n i) :
    ((rawTerminal).map (fun z => decide (∃ p, z.2 = some p ∧ event I f n i normal p.transcript))) true ≤
      cap I f n i normal := by
  change mass rawTerminal _ ≤ _
  unfold beforeRead
  rw [OwfCommit.V19SecondTerminalMass.bind_mass]
  apply expect_le_const
  intro z
  rw [mass,PMF.map_comp]
  have same : ((fun v => decide (∃ p, v.2 = some p ∧ event I f n i normal p.transcript)) ∘
        (fun p => (z,p))) = terminalTest I f (C := C) (R I f) n (fun t => decide (event I f n i normal t)) := by
    funext p
    cases p <;> simp [terminalTest]
  rw [same]
  exact fresh_event_le I f D n i normal ⟨t,⟨mask,control,z.2,memory⟩⟩ clock

/-- The lookahead's original threshold-failure probability. The
post-mask clock suffices and aborts retain their original mass. -/
theorem threshold_probability_le (clock : t.length = preKey I f n i) :
    ((trial).map (fun z => decide (failure I f n i normal positive z.2))) true ≤ cap I f n i normal :=
  (cover_event I f D n i normal L negate positive W plan t mask control memory ρ).trans
    ((lookahead_predicate_le I f D (R I f) n i normal L negate positive W plan t mask control memory ρ
      (event I f n i normal)).trans (beforeRead_event_le I f D n i normal W plan t mask control memory ρ clock))

/-- The public statistical term in the real-valued source-miss bound. -/
theorem thresholdFailure_le (clock : t.length = preKey I f n i) :
    V19SourceMiss.mass trial (fun z => failure I f n i normal positive z.2) ≤
      SecondPhaseRawCut.manuscriptRate (V19SecondRootBudget.arity (F := F) n) (V19Parameters.k n) 52
        ((V19SecondRootBudget.root I.wire f n normal i).outputWidth +
          (V19SecondRootBudget.root I.wire f n normal i).challenges) := by
  have bound := ENNReal.toReal_mono (show cap I f n i normal ≠ ⊤ from ENNReal.ofReal_ne_top)
    (threshold_probability_le I f D n i normal L negate positive W plan t mask control memory ρ clock)
  change V19SourceMiss.mass trial (fun z => failure I f n i normal positive z.2) ≤
    (ENNReal.ofReal (SecondPhaseRawCut.manuscriptRate (V19SecondRootBudget.arity (F := F) n) (V19Parameters.k n) 52
      ((V19SecondRootBudget.root I.wire f n normal i).outputWidth +
        (V19SecondRootBudget.root I.wire f n normal i).challenges))).toReal at bound
  rw [ENNReal.toReal_ofReal (by unfold SecondPhaseRawCut.manuscriptRate; positivity)] at bound
  exact bound

end Lookahead

end
end OwfCommit.V19SecondPhysicalMiss
