import OwfCommit.Binding.SecondPhase.SecondTerminalMass
import OwfCommit.Binding.SecondPhase.SecondPublicEvent
import OwfCommit.Binding.SecondPhase.SecondAckPrefix
import OwfCommit.Binding.SourceGuessEffect

/-! Factor the measured native continuation at the second-mask boundary,
and remove its later aborts only in the direction of an upper bound. -/
namespace OwfCommit.SecondTerminalCut

open NativeSenderOpening TwoPhaseCommitment KeyInjection PrivateStopping
open PublicHashKey OrderedArrival FirstHitContinuation CausalIH
open SecondTerminalMass SecondPublicEvent
open scoped Classical ENNReal

open private OwfCommit.FreshParent.interval_clock from OwfCommit.Recording.Roots.FreshParent
open private OwfCommit.SourceMiss.suffix_prefix from OwfCommit.Recording.Coverage.SourceMiss
open private OwfCommit.SecondTerminalMass.bind_mass from OwfCommit.Binding.SecondPhase.SecondTerminalMass
open private OwfCommit.SubtreeTupleLaw.expect_mono_support from OwfCommit.Trees.SubtreeTupleLaw

noncomputable section

private theorem suffix_split {C : Circuit} (A : Schedule) (R : PublicStop.Rule) (n j first rest : ℕ)
    (p : Option (Native (C := C) A n R)) :
    suffix A n R j p (first+rest) =
      (suffix A n R j p first).bind (fun q => suffix A n R (j+first) q rest) := by
  induction rest with
  | zero => simp [suffix,PMF.bind_pure]
  | succ rest ih =>
    rw [Nat.add_succ,suffix,ih,PMF.bind_bind]
    apply congrArg (PMF.bind (suffix A n R j p first))
    funext q
    rw [suffix,Nat.add_assoc]

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol

variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (tape : Tape (A I f) n) (saved : Option (Saved D))

private abbrev ackClock := SecondAckPrefix.secondStart I.wire f n i
private abbrev stopClock := maskClock I f n normal i

/-- The physical pre-mask law. Retain all prior aborts, and execute exactly
the second jobs on the same fixed receiver tape. -/
def cutLaw : PMF (Option (Row D)) :=
  (SecondAckPrefix.acknowledge I f D R n i tape saved).bind fun entry =>
    OrderedSuffix.interval (A I f) n D R tape (ackClock I f n i) entry ((A I f).secondRounds n)

private theorem cut_within :
    stopClock I f n i normal ≤ (P I f R).rounds n := by
  let A₀ := A I f
  have rounds : (P I f R).rounds n = A₀.copies.count n * A₀.copies.span n := by
    change (if (A I f).normal n then A₀.copies.count n*A₀.copies.span n else 1) = _
    simp only [normal,ite_true]
  have blocks : (i.val+1)*A₀.copies.span n ≤ A₀.copies.count n*A₀.copies.span n :=
    Nat.mul_le_mul_right _ i.isLt
  rw [Nat.add_mul,Nat.one_mul] at blocks
  have boundary := maskClock_succ I f n normal i
  change maskClock I f n normal i + 1 = i.val * A₀.copies.span n + A₀.copies.span n at boundary
  rw [rounds]
  exact (Nat.le_succ _).trans (boundary.le.trans blocks)

/-- Mask, later copies and aborts remain in a genuine suffix on the same
terminal positions. Forgetting recorder memory changes no sender outputs. -/
theorem unfilteredTerminal_eq_cut :
    OrderedFresh.unfilteredTerminal I f D R n i tape saved =
      (cutLaw I f D R n i tape saved).bind fun p =>
        suffix (A I f) n R (stopClock I f n i normal)
          (SecondAckPrefix.nativePosition I f D R n tape p)
          ((P I f R).rounds n-stopClock I f n i normal) := by
  rw [SecondAckPrefix.unfilteredTerminal_eq I f D R n i normal tape saved,cutLaw,PMF.bind_bind]
  apply congrArg (PMF.bind (SecondAckPrefix.acknowledge I f D R n i tape saved))
  funext p
  let j := ackClock I f n i
  let k := (A I f).secondRounds n
  let finish := stopClock I f n i normal
  let horizon := (P I f R).rounds n
  have stop : j+k = finish := (maskClock_eq I f n normal i).symm
  have low : finish ≤ horizon := cut_within I f R n i normal
  have length : horizon-j = k+(horizon-finish) := by omega
  change suffix (A I f) n R j (SecondAckPrefix.nativePosition I f D R n tape p) (horizon-j) = _
  rw [length,suffix_split,stop]
  have mapped : (OrderedSuffix.interval (A I f) n D R tape j p k).map
      (SecondAckPrefix.nativePosition I f D R n tape) =
      suffix (A I f) n R j (SecondAckPrefix.nativePosition I f D R n tape p) k :=
    SourceGuessEffect.interval_forget I f n R D tape j k p
  rw [← mapped,PMF.bind_map]
  rfl

/-- The supported physical cut rows have the scheduled pre-mask clock. -/
theorem cutLaw_clock
    (atClock : ∀ m, saved = some m → m.transcript.length = PreKeyExecution.boundary (A I f) n i)
    {p : Row D} (seen : some p ∈ (cutLaw I f D R n i tape saved).support) :
    p.transcript.length = stopClock I f n i normal := by
  obtain ⟨entry,ack,live⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  have entryClock : ∀ q, entry = some q → q.transcript.length = ackClock I f n i := by
    intro q eq
    rw [eq] at ack
    exact SecondAckPrefix.acknowledge_clock I f D R n i atClock ack
  change p.transcript.length = maskClock I f n normal i
  rw [maskClock_eq]
  exact OwfCommit.FreshParent.interval_clock I.wire f D R n tape (ackClock I f n i)
    ((A I f).secondRounds n) entry entryClock live

variable (slack : ℕ)

/-- Score the public event on the actual retained row. A prior abort has
zero score. -/
def rowTest : Option (Row D) → Bool :=
  fun p => p.elim false (fun q => decide (event I f n normal i slack q.transcript))

private theorem after_le (p : Option (Row D))
    (atCut : ∀ q, p = some q → q.transcript.length = stopClock I f n i normal) :
    mass (suffix (A I f) n R (stopClock I f n i normal)
      (SecondAckPrefix.nativePosition I f D R n tape p)
      ((P I f R).rounds n-stopClock I f n i normal))
      (terminalTest I f (C := C) R n (fun t => decide (event I f n normal i slack t))) ≤
        if rowTest I f D n i normal slack p then 1 else 0 := by
  by_cases yes : rowTest I f D n i normal slack p = true
  · rw [ite_eq_left yes]
    exact PMF.coe_le_one _ _
  · rw [ite_eq_right yes]
    apply le_of_eq
    apply (PMF.apply_eq_zero_iff _ _).mpr
    intro seen
    obtain ⟨out,live,reported⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases out with _ | q
    · cases reported
    obtain ⟨entry,started,initial⟩ := OwfCommit.SourceMiss.suffix_prefix (A I f) n R _ _ _ live
    rcases p with _ | p
    · cases started
    have same : p.transcript = entry.transcript :=
      congrArg Position.transcript (Option.some.inj started)
    obtain ⟨tail,history⟩ := initial
    have completed := (atCut p rfl).ge
    have fact : event I f n normal i slack q.transcript := of_decide_eq_true reported
    rw [← same] at history
    have lastWire : q.transcript = p.transcript ++ tail := history.symm
    rw [lastWire] at fact
    have prior := (event_append I f n normal i slack p.transcript tail completed).mp fact
    exact yes (decide_eq_true prior)

/-- A terminal event cannot carry more mass than this event on the
unconditioned physical pre-mask interval. Later aborts only remove mass. -/
theorem mass_le
    (atClock : ∀ m, saved = some m → m.transcript.length = PreKeyExecution.boundary (A I f) n i) :
    mass (OrderedFresh.unfilteredTerminal I f D R n i tape saved)
        (terminalTest I f (C := C) R n (fun t => decide (event I f n normal i slack t))) ≤
      mass (cutLaw I f D R n i tape saved) (rowTest I f D n i normal slack) := by
  rw [unfilteredTerminal_eq_cut I f D R n i normal tape saved,OwfCommit.SecondTerminalMass.bind_mass]
  change _ ≤ ((cutLaw I f D R n i tape saved).map (rowTest I f D n i normal slack)) true
  rw [← expect_indicator]
  apply OwfCommit.SubtreeTupleLaw.expect_mono_support
  intro p seen
  apply after_le I f D R n i normal tape slack p
  intro q eq
  rw [eq] at seen
  exact cutLaw_clock I f D R n i normal tape saved atClock seen

end
end OwfCommit.SecondTerminalCut
