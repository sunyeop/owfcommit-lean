import V19MarkedHeader

/-! Score the original native share on a marked terminal row and identify
it with the two physical opening sectors selected by the saved digest. -/
namespace OwfCommit.V19MarkedNative

open CompilerTarget NativeSenderOpening TwoPhaseCommitment V19PublicKey V19KeyInjection V19RecordedRun
open V19PrivateStopping
open scoped Classical ComplexOrder ENNReal

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)

private abbrev S := V19Grid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
private abbrev Terminal := Position C (P I f R) n

variable (i : Fin ((S I f).copies.count n))

/-- The share chosen by this copy is its component in the native XOR opening. -/
def shareIndex (normal : (S I f).normal n = true) (test : OpeningTest) :
    Fin ((S I f).copies.honestOpening.shareLabels (R.restrictedTest n test) n).length :=
  ⟨((S I f).copies.pair n i).1.val, by
    rw [HonestOpeningRealization.shareLabels_length]
    change _ < if (S I f).normal n then (S I f).copies.componentsPred n+1 else 1
    rw [normal]
    exact ((S I f).copies.pair n i).1.isLt⟩

/-- The signed acceptance difference of the actual native share test on a live position. -/
def positionGap (normal : (S I f).normal n = true) (negate : Bool) (p : Terminal I f C R n) : ℝ :=
  let test := localTest C (P I f R) n p
  let restricted := R.restrictedTest n test
  let label := (S I f).copies.honestOpening.shareLabels restricted n
  let accept := fun measure => OpeningHybrid.probability
    (OpeningHybrid.share restricted (S I f).copies.protocol n label negate (shareIndex I f R n i normal test) measure)
  accept false - accept true

def positionVerified (p : Terminal I f C R n) : ℝ :=
  ((localTest C (P I f R) n p).challengeState (P I f R) n false).trace.re

variable {W : ℕ}

abbrev Draw := V19MarkedDraw.Draw (C := C) (F := F) (S I f) n R W

/-- Abort and absence of a first mark contribute zero to the native gap. -/
def rawGap (normal : (S I f).normal n = true) (negate : Bool) (u : Draw I f C R n (W := W)) : ℝ :=
  u.2.2.elim 0 (positionGap I f C R n i normal negate)

def rawVerified (u : Draw I f C R n (W := W)) : ℝ :=
  u.2.2.elim 0 (positionVerified I f C R n)

theorem gap_zero_of_state (normal : (S I f).normal n = true) (negate : Bool)
    (p : Terminal I f C R n)
    (zero : (localTest C (P I f R) n p).challengeState (P I f R) n false = 0) :
    positionGap I f C R n i normal negate p = 0 ∧ positionVerified I f C R n p = 0 := by
  let test := localTest C (P I f R) n p
  have traceZero : positionVerified I f C R n p = 0 := by simp [positionVerified,zero]
  have bound := OpeningHybrid.share_gap_half (R.restrictedTest n test) (S I f).copies.protocol n
    ((S I f).copies.honestOpening.shareLabels (R.restrictedTest n test) n) negate
    (shareIndex I f R n i normal test)
  have mass : ((R.restrictedTest n test).challengeState (S I f).copies.protocol n false).trace.re =
      positionVerified I f C R n p :=
    congrArg (fun q : Operator test.dim => q.trace.re)
      (R.challenge_restricted (S I f).copies.protocol n test false)
  have flat : |positionGap I f C R n i normal negate p| ≤ 0 := by
    simpa only [positionGap,mass,traceZero,zero_div] using bound
  exact ⟨abs_eq_zero.mp (le_antisymm flat (abs_nonneg _)),traceZero⟩

/-- If no verification basis word is accepted, both native scores vanish. -/
theorem verified_absent (normal : (S I f).normal n = true) (negate : Bool)
    (p : Terminal I f C R n)
    (absent : ∀ a : Fin C.output, (P I f R).verify n p.transcript
      (C.bit p.transcript p.control a) (C.witness p.transcript p.control a) = false) :
    positionGap I f C R n i normal negate p = 0 ∧ positionVerified I f C R n p = 0 := by
  apply gap_zero_of_state I f C R n i normal negate p
  ext a b : 1
  simp [OpeningTest.challengeState, localTest, absent a]

private theorem parsed_exclusive (p : Terminal I f C R n)
    {one : V19OpeningReadout.Row (S I f) R n i (localTest C (P I f R) n p)}
    {two : V19SecondReadout.Row (S I f) R n i (localTest C (P I f R) n p)}
    (first : V19SenderCollision.parse (S I f) R C n i p = some one)
    (second : V19SecondReadout.parse (S I f) R C n i p = some two) : False := by
  have a := one.header
  have b := two.header
  rw [V19SenderCollision.parse_transcript (S I f) R C n i p first] at a
  rw [← V19SenderUnlisted.parse_transcript C I.wire f R n i second] at b
  have same := congrArg (fun h => h.second) (Option.some.inj (a.symm.trans b))
  exact Bool.false_ne_true (one.first.symm.trans (same.trans two.second))

private theorem cast_eq {a b : ℕ} (e : a = b) (x : Bits a) :
    NativeTrialCoupling.castWord e x = (Equiv.cast (congrArg Bits e)) x := by cases e; rfl

private theorem unlisted_of_miss (p : Terminal I f C R n) (saved : Slots F n W) (tape : Tape (S I f) n)
    (tapeEq : p.tape = tape) (answered : V19SenderKey.Answered (P I f R) n tape p.transcript)
    {row : V19SecondReadout.Row (S I f) R n i (localTest C (P I f R) n p)}
    (parsed : V19SecondReadout.parse (S I f) R C n i p = some row)
    (miss : ¬ V19RecordedCollision.hit I f n i saved tape row.head.hash) :
    V19UnlistedOpening.unlistedDigest row (V19RecordedSecond.savedWords n saved) := by
  have header := row.header
  rw [← V19SenderUnlisted.parse_transcript C I.wire f R n i parsed] at header
  have key := V19SenderKey.header_key_of_replies C (S I f) n i R row.normal (p := p)
    (by rwa [tapeEq]) header
  have nativeKey : V19UnlistedOpening.key row = V19RecordedCollision.tapeKey I f n i tape := by
    unfold V19UnlistedOpening.key V19RecordedCollision.tapeKey
    rw [cast_eq,key,tapeEq,layout_read]
  intro x member equal
  have inList : x ∈ (List.ofFn saved).filterMap id := member
  obtain ⟨item,present,read⟩ := List.mem_filterMap.mp inList
  obtain ⟨l,value⟩ := List.mem_ofFn.mp present
  exact miss ⟨l,x,value.trans read,nativeKey ▸ equal⟩

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- The native score is the sum of the two opening sectors when the live
row's header agrees with the private list and branch selected by the run. -/
theorem row_scores [NeZero W] (normal : (S I f).normal n = true)
    (u : Draw I f C R n (W := W))
    (compatible : ∀ p : Terminal I f C R n, u.2.2 = some p →
      p.tape = u.2.1 ∧ V19SenderKey.Answered (P I f R) n u.2.1 p.transcript ∧
      ∀ head, ((S I f).setup n).parseHeader (r₁ := (S I f).firstRounds n)
        ((S I f).copies.readCopy n p.transcript i) = some head →
        (head.second = false → V19RecordedCollision.hit I f n i u.1 u.2.1 head.hash) ∧
        (head.second = true → ¬ V19RecordedCollision.hit I f n i u.1 u.2.1 head.hash)) :
    rawGap I f C R n i normal negate u = (V19RecordedCollision.sector I f C R n i negate u).1 +
      (V19RecordedSecond.measurement I f C R n i L negate positive u).gap ∧
    rawVerified I f C R n u = (V19RecordedCollision.sector I f C R n i negate u).2 +
      (V19RecordedSecond.measurement I f C R n i L negate positive u).verified := by
  rcases u with ⟨saved,tape,_ | p⟩
  · simp [rawGap,rawVerified,V19RecordedCollision.sector,V19RecordedSecond.measurement,
      V19SenderUnlisted.measure,V19SenderUnlisted.skipped]
  · obtain ⟨tapeEq,answered,select⟩ := compatible p rfl
    cases first : V19SenderCollision.parse (S I f) R C n i p with
    | none =>
      cases second : V19SecondReadout.parse (S I f) R C n i p with
      | none =>
        have zero : (localTest C (P I f R) n p).challengeState (P I f R) n false = 0 := by
          by_contra nonzero
          have parsed := V19MarkedHeader.parse_of_verified_state i normal p nonzero
          simp [first,second] at parsed
        have h := gap_zero_of_state I f C R n i normal negate p zero
        simpa [rawGap,rawVerified,V19RecordedCollision.sector,V19RecordedSecond.measurement,
          V19SenderUnlisted.measure,V19SenderUnlisted.skipped,first,second] using h
      | some row =>
        have header := row.header
        rw [← V19SenderUnlisted.parse_transcript C I.wire f R n i second] at header
        have miss := (select row.head header).2 row.second
        have absent := unlisted_of_miss I f C R n i p saved tape tapeEq answered second miss
        simp only [rawGap,rawVerified,Option.elim_some,V19RecordedCollision.sector,first,
          V19RecordedSecond.measurement,V19SenderUnlisted.measure,second,V19SenderUnlisted.beforeKey,
          absent,ite_true,zero_add]
        exact ⟨rfl,rfl⟩
    | some row =>
      have second : V19SecondReadout.parse (S I f) R C n i p = none := by
        cases h : V19SecondReadout.parse (S I f) R C n i p with
        | none => rfl
        | some alt => exact (parsed_exclusive I f C R n i p first h).elim
      have header := row.header
      rw [V19SenderCollision.parse_transcript (S I f) R C n i p first] at header
      have hit := (select row.head header).1 row.first
      simp only [rawGap,rawVerified,Option.elim_some,V19RecordedCollision.sector,first,hit,ite_true,
        V19RecordedSecond.measurement,V19SenderUnlisted.measure,second,V19SenderUnlisted.skipped,add_zero]
      exact ⟨rfl,rfl⟩

/-- On the actual fair marked support, the branch and digest conditions are
forced by the physical mark and the terminal wire. -/
theorem fair_scores [NeZero W] (normal : (S I f).normal n = true)
    (D : Recording C) (readMemory : D.Memory → V19ScheduledRecorder.Lists F (S I f) n W)
    (active : Active (S I f) n) (u : Draw I f C R n (W := W))
    (live : u ∈ (V19MarkedDraw.fair D (S I f) n R
      (fun j t m s => V19ScheduledRecorder.choose I f n j t m (readMemory s)) active readMemory i).support) :
    rawGap I f C R n i normal negate u = (V19RecordedCollision.sector I f C R n i negate u).1 +
      (V19RecordedSecond.measurement I f C R n i L negate positive u).gap ∧
    rawVerified I f C R n u = (V19RecordedCollision.sector I f C R n i negate u).2 +
      (V19RecordedSecond.measurement I f C R n i L negate positive u).verified := by
  apply row_scores I f C R n i L negate positive normal u
  intro p h
  rcases u with ⟨saved,tape,_ | q⟩
  · cases h
  · change some q = some p at h
    obtain rfl := Option.some.inj h
    exact V19MarkedHeader.fair_sectors I f readMemory active normal i live

end
end OwfCommit.V19MarkedNative
