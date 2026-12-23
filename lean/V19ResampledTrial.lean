import V19PastCoins
import V19FutureTape

/-! Run the physical forced continuation from the saved post-mask row with
independent fresh coins and a fixed value for the spent tape coordinates. -/
namespace OwfCommit.V19ResampledTrial

open TwoPhaseCommitment NativeSenderOpening V19KeyInjection V19PrivateStopping CompilerTarget Matrix
open V19FutureTape V19PublicKey V19RecordedRun V19OrderedArrival
open scoped Classical ENNReal

noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f

variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)

abbrev width := firstWidth I.wire f n normal i
private abbrev fit := firstWidth_le I.wire f n normal i
private abbrev cut := V19PreKeyExecution.boundary (A I f) n i

abbrev PastTape := Past (A I f) n i (width I f n i normal)
abbrev SecondTape := Bits ((A I f).treeReceiver n - width I f n i normal)
abbrev LaterTape := Later (A I f) n i → Bits ((A I f).copies.receiverWidth n)
abbrev FutureTape := Future (A I f) n i (width I f n i normal)

def blankPast : PastTape I f n i normal := (fun _ => false, fun _ _ => false)

def tape (future : FutureTape I f n i normal) : Tape (A I f) n :=
  join (A I f) n i (fit I f n i normal) true (blankPast I f n i normal) future

/-- The tape used to replay a given key and freshly drawn continuation.
The mask has already been emitted when the replay starts. -/
def keyTape (key : Index.Keys F n) (second : SecondTape I f n i normal)
    (later : LaterTape I f n i) : Tape (A I f) n :=
  tape I f n i normal ((V19KeyInjection.send I f n key, second), later)

theorem sameFuture_join (b : Bool) (past old : PastTape I f n i normal)
    (future : FutureTape I f n i normal) :
    V19PastCoins.SameFuture I.wire f n normal i
      (join (A I f) n i (fit I f n i normal) b past future)
      (join (A I f) n i (fit I f n i normal) b old future) := by
  have x := join_selected (A I f) n i (fit I f n i normal) b past future
  have y := join_selected (A I f) n i (fit I f n i normal) b old future
  refine ⟨x.1.trans y.1.symm,x.2.1.trans y.2.1.symm,?_,?_⟩
  · apply splitTree_right_agree (fit I f n i normal)
    exact (congrArg Prod.snd x.2.2).trans (congrArg Prod.snd y.2.2).symm
  · intro j late
    exact (join_late (A I f) n i (fit I f n i normal) b past future ⟨j,late⟩).trans
      (join_late (A I f) n i (fit I f n i normal) b old future ⟨j,late⟩).symm

variable {W : ℕ} (slots : D.Memory → Fin ((A I f).copies.count n) → Slots F n W)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

theorem physicalRead_join (past : PastTape I f n i normal) (future : FutureTape I f n i normal)
    (saved : Option (Saved D)) (reached : ∀ m, saved = some m → cut I f n i ≤ m.transcript.length) :
    V19OrderedFresh.physicalRead I f D R n i slots L negate positive
      (join (A I f) n i (fit I f n i normal) true past future) saved =
    V19OrderedFresh.physicalRead I f D R n i slots L negate positive (tape I f n i normal future) saved := by
  cases saved with
  | none => rfl
  | some m =>
    apply V19PastCoins.physicalRead_eq
    · exact sameFuture_join I f n i normal true past (blankPast I f n i normal) future
    · exact reached m rfl

/-- Continuation at an externally supplied key, from the original measured
mask, control and posterior. This kernel needs no spent coin coordinates. -/
def trialAtKey (key : Index.Keys F n) (saved : Option (Saved D)) : PMF (Option (Bits (F.width n))) :=
  (PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
    (PMF.uniformOfFintype (LaterTape I f n i)).bind fun later =>
      V19OrderedFresh.physicalRead I f D R n i slots L negate positive
        (keyTape I f n i normal key second later) saved

def trial (saved : Option (Saved D)) : PMF (Option (Bits (F.width n))) :=
  (Index.keys F n).bind fun key => trialAtKey I f D R n i normal slots L negate positive key saved

theorem trialAtKey_abort (key : Index.Keys F n) :
    trialAtKey I f D R n i normal slots L negate positive key none = PMF.pure none := by
  simp [trialAtKey,V19OrderedFresh.physicalRead,V19OrderedFresh.unfilteredTerminal,complete,
    V19ForcedCertificate.freshRead,V19ForcedCertificate.reflectedWords,PMF.pure_map,Option.filter]

theorem trialAtKey_eq (key : Index.Keys F n) (past : PastTape I f n i normal)
    (m : Saved D) (reached : cut I f n i ≤ m.transcript.length) :
    trialAtKey I f D R n i normal slots L negate positive key (some m) =
      (PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
        (PMF.uniformOfFintype (LaterTape I f n i)).bind fun later =>
          V19OrderedFresh.physicalRead I f D R n i slots L negate positive
            (join (A I f) n i (fit I f n i normal) true past ((V19KeyInjection.send I f n key, second), later))
            (some m) := by
  unfold trialAtKey
  apply congrArg (PMF.bind (PMF.uniformOfFintype (SecondTape I f n i normal)))
  funext second
  apply congrArg (PMF.bind (PMF.uniformOfFintype (LaterTape I f n i)))
  funext later
  symm
  exact physicalRead_join I f D R n i normal slots L negate positive past
    ((V19KeyInjection.send I f n key, second), later) (some m)
    (fun other eq => (Option.some.inj eq) ▸ reached)

/-- At a fixed external key, average the native effects over the two
independent fresh coin blocks on the saved sender register. -/
def fixedKeyEffect (key : Index.Keys F n) (listed : Slots F n W) (t : Transcript) (mask : Message)
    (control : C.Control) (x : Option (Bits (F.width n))) : Operator C.memory :=
  ∑ second : SecondTape I f n i normal, (PMF.uniformOfFintype _ second).toReal •
    ∑ later : LaterTape I f n i, (PMF.uniformOfFintype _ later).toReal •
      V19NativeTrial.postMaskEffect I f R n i L negate positive listed
        (keyTape I f n i normal key second later) t mask control x

private theorem bindAtom {X Y : Type} [Fintype X] (μ : PMF X) (read : X → PMF Y) (x : Y) :
    ((μ.bind read) x).toReal = ∑ z, (μ z).toReal * (read z x).toReal := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro z _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem bornAverage {N : ℕ} {Y : Type} [Fintype Y] (ρ : Operator N) (w : Y → ℝ)
    (E : Y → Operator N) : OpeningHybrid.born (∑ y, w y • E y) ρ =
      ∑ y, w y * OpeningHybrid.born (E y) ρ := by
  simp [OpeningHybrid.born,Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]

theorem trialAtKey_atom (key : Index.Keys F n) (m : Saved D) (x : Option (Bits (F.width n)))
    (idle : ∀ p : Row D, emit D (V19BranchExecution.answerAt (A I f) n i) p =
      ((C.send (V19BranchExecution.answerAt (A I f) n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    ((trialAtKey I f D R n i normal slots L negate positive key (some m)) x).toReal =
      OpeningHybrid.born (fixedKeyEffect I f R n i normal L negate positive key (slots m.emission.memory i)
        m.transcript m.emission.digest m.emission.control x) m.emission.state.density := by
  rw [trialAtKey,bindAtom,fixedKeyEffect,bornAverage]
  apply Finset.sum_congr rfl
  intro second _
  rw [bindAtom,bornAverage]
  apply congrArg (HMul.hMul _)
  apply Finset.sum_congr rfl
  intro later _
  rw [V19NativeTrial.postMask_atom I f D R n i L negate positive _ m slots idle]

variable (choose : Predicate D (A I f) n) (active : Active (A I f) n)

/-- The mask law includes the actual stopped root measurement. Past tape is
sampled inside this stage and the law returns only the saved row. -/
def capture : PMF (Option (Saved D)) :=
  (PMF.uniformOfFintype (PastTape I f n i normal)).bind fun past =>
    savedMask I.wire f D R n i choose active
      (join (A I f) n i (fit I f n i normal) true past (blankFuture (A I f) n i (width I f n i normal)))

theorem capture_clock {m : Saved D} (live : some m ∈ (capture I f D R n i normal choose active).support) :
    m.transcript.length = cut I f n i := by
  obtain ⟨past,_,atMask⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  exact emission_clock D (A I f) n R choose active _ i atMask

/-- The physical forced experiment equals the true capture followed by the
native key sampler and the replay kernel. All abort mass is included. -/
theorem experiment : V19OrderedFresh.experiment I f D R n i choose active slots L negate positive =
    (capture I f D R n i normal choose active).bind (trial I f D R n i normal slots L negate positive) := by
  rw [V19FutureTape.experiment I f D R n i normal choose active slots L negate positive]
  unfold capture
  rw [PMF.bind_bind]
  dsimp only
  apply congrArg (PMF.bind (PMF.uniformOfFintype (PastTape I f n i normal)))
  funext past
  let start := join (A I f) n i (fit I f n i normal) true past (blankFuture (A I f) n i (width I f n i normal))
  let μ := savedMask I.wire f D R n i choose active start
  apply (PMF.bindOnSupport_eq_bind μ _).symm.trans
  refine Eq.trans ?_ (PMF.bindOnSupport_eq_bind μ _)
  apply congrArg (PMF.bindOnSupport μ)
  funext saved live
  unfold trial trialAtKey
  rw [future_key I f n i]
  apply congrArg (PMF.bind (Index.keys F n))
  funext key
  apply congrArg (PMF.bind (PMF.uniformOfFintype (SecondTape I f n i normal)))
  funext second
  apply congrArg (PMF.bind (PMF.uniformOfFintype (LaterTape I f n i)))
  funext later
  apply physicalRead_join
  intro m eq
  subst saved
  exact (emission_clock D (A I f) n R choose active start i live).ge

end
end OwfCommit.V19ResampledTrial
