import OwfCommit.Recording.HeavySources.WitnessInstrument
import OwfCommit.Recording.HeavySources.PostMask
import OwfCommit.Recording.HeavySources.ReportCount

/-! The fresh post-mask circuit retains one joint opening at all native
source slots and uses the actual key and remaining receiver coins. -/
namespace OwfCommit.HeavyFreshTrial

open ClassicalInteraction TwoPhaseCommitment NativeSenderOpening ProverInstruments SourceStopExecution
open PublicHashKey KeyInjection PrivateStopping OrderedArrival ResampledTrial
open HeavySourceContinuation HeavyWitnessInstrument SampledWitness
open scoped Classical ENNReal
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (R : PublicStop.Rule) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev sites := ProtectedMiss.sitesAt I f n
private abbrev indices := ProtectedMiss.indicesAt n
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)

abbrev Opened := Option (Fin (sites I f n) → Option (Fin (indices n) × Bits n))

/-- A single successfully read report supplies every slot. A malformed
or missing source tag gives no reading for its slot. -/
def encode (report : Option (Report C (F.width n))) : Opened I f n :=
  report.map fun q site =>
    (tagAt I f n i normal site.val q).bind fun tag =>
      if tag.id = (HeavyReportCount.slotJob I f n i normal site).1
      then some (tag.index,tag.preimage) else none

def observation (x : Opened I f n) (site : Fin (sites I f n)) : Option (Fin (indices n) × Bits (d n)) :=
  (x.bind fun read => read site).map fun (z,preimage) => (z,f n preimage)

theorem observation_encode (report : Option (Report C (F.width n))) (site : Fin (sites I f n)) :
    observation I f n (encode I f n i normal report) site =
      HeavyReportCount.observation I f n i normal report site := by
  cases report with
  | none => rfl
  | some q =>
    have step (tag : Tag n) :
        (if tag.id = (HeavyReportCount.slotJob I f n i normal site).1
          then some (tag.index,tag.preimage) else none).map (fun p => (p.1,f n p.2)) =
        if tag.id = (HeavyReportCount.slotJob I f n i normal site).1
          then some (tag.index,f n tag.preimage) else none := by split <;> rfl
    change ((tagAt I f n i normal site.val q).bind _).map _ = (tagAt I f n i normal site.val q).bind _
    cases tagAt I f n i normal site.val q with
    | none => rfl
    | some tag => exact step tag

variable (C) (L : InstrumentReflection.Implementation C)
  (negate : Bool) (positive : 1 ≤ n)

private abbrev P := R.protocol (A I f).copies.protocol

/-- At the public terminal row, decode the one reflected witness and
retain its native source coordinates as a joint finite outcome. -/
def terminal (blank : Fin C.memory) (tape : Tape (A I f) n) (t : Transcript) (c : C.Control) :
    Instrument (Opened I f n) C.memory :=
  RecorderMarginals.readout (native I f C R n i L negate positive blank tape t c)
    (encode I f n i normal ∘ decode (F := F) C n t c)

theorem terminal_law (blank : Fin C.memory) (p : Position C (P I f R) n) :
    Quantum.law (terminal I f C R n i normal L negate positive blank p.tape p.transcript p.control) p.state =
      (sampleTerminal I f C R n i L negate positive (some p)).map (encode I f n i normal) := by
  unfold terminal
  rw [law_readout,← PMF.map_comp,native_law]

private abbrev fixed (blank : Fin C.memory) (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (c : C.Control) :=
  HeavyPostMask.instrument I f R n i (none : Opened I f n)
    (terminal I f C R n i normal L negate positive blank) tape t mask c

/-- Sample the true key, the independent selected second block and later
tapes before executing the compiled native post-mask continuation. -/
def fresh (blank : Fin C.memory) (t : Transcript) (mask : Message) (c : C.Control) :
    Instrument (Opened I f n) C.memory :=
  letI : Fintype (Index.Keys F n) := I.finiteKeys n
  InstrumentComposition.mix (Index.keys F n) fun key =>
    InstrumentComposition.mix (PMF.uniformOfFintype (SecondTape I f n i normal)) fun second =>
      InstrumentComposition.mix (PMF.uniformOfFintype (LaterTape I f n i)) fun later =>
        fixed I f C R n i normal L negate positive blank (keyTape I f n i normal key second later) t mask c

variable {C} (D : Recording C)
private abbrev digest := BranchExecution.answerAt (A I f) n i

private theorem fixed_law (blank : Fin C.memory) (tape : Tape (A I f) n) (m : Saved D)
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    Quantum.law
        (fixed I f C R n i normal L negate positive blank tape m.transcript m.emission.digest m.emission.control)
        m.emission.state =
      ((OrderedFresh.unfilteredTerminal I f D R n i tape (some m)).bind
        (sampleTerminal I f C R n i L negate positive)).map (encode I f n i normal) := by
  apply (HeavyPostMask.instrument_law I f R n i (none : Opened I f n)
    (terminal I f C R n i normal L negate positive blank) D tape m idle).trans
  rw [PMF.map_bind]
  congr 1
  funext o
  cases o with
  | none => simp [ContinuationTrial.BornRead.run,sampleTerminal,encode,PMF.pure_map]
  | some p => exact terminal_law I f C R n i normal L negate positive blank p

/-- Reading the compiled fresh instrument has the actual terminal report
law, with aborts and all source coordinates jointly preserved. -/
theorem fresh_law (blank : Fin C.memory) (m : Saved D)
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    Quantum.law (fresh I f C R n i normal L negate positive blank m.transcript m.emission.digest m.emission.control)
        m.emission.state =
      (sample I f R n i normal L negate positive D m).map (encode I f n i normal) := by
  let _ : Fintype (Index.Keys F n) := I.finiteKeys n
  let afterCoins := fun key second later =>
    fixed I f C R n i normal L negate positive blank (keyTape I f n i normal key second later)
      m.transcript m.emission.digest m.emission.control
  let seconds := PMF.uniformOfFintype (SecondTape I f n i normal)
  let laters := PMF.uniformOfFintype (LaterTape I f n i)
  let afterKey := fun key => InstrumentComposition.mix seconds fun second =>
    InstrumentComposition.mix laters (afterCoins key second)
  simp only [sample,PMF.map_bind]
  apply (PrivateRootTrial.law_mix (Index.keys F n) afterKey m.emission.state).trans
  apply congrArg (PMF.bind (Index.keys F n))
  funext key
  apply (PrivateRootTrial.law_mix seconds
    (fun second => InstrumentComposition.mix laters (afterCoins key second)) m.emission.state).trans
  apply congrArg (PMF.bind seconds)
  funext second
  apply (PrivateRootTrial.law_mix laters (afterCoins key second) m.emission.state).trans
  apply congrArg (PMF.bind laters)
  funext later
  simpa only [PMF.map_bind] using
    fixed_law I f R n i normal L negate positive D blank (keyTape I f n i normal key second later) m idle

end
end OwfCommit.HeavyFreshTrial
