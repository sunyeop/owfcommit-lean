import OwfCommit.Binding.PrivateRootTrial

/-! The native post-mask circuit can end in any finite instrument.
The public key reply, digest exchange, suffix, and aborts are the ones in
the unfiltered sender process. -/
namespace OwfCommit.HeavyPostMask

open ClassicalInteraction CompilerTarget NativeSenderOpening PrefixExecution ProverInstruments SourceStopExecution
open PublicHashKey PrivateStopping KeyInjection BranchExecution OrderedArrival
open TrialDilation
open ContinuationTrial (BornRead)
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.ContinuationTrial.digestStep from OwfCommit.Binding.ContinuationTrial

variable {C : Circuit} {P : BitProtocol} {n : ℕ} {X : Type} [Fintype X]

/-- The outcome law and the Born effect are induced by the very same
terminal Kraus matrices. -/
def bornRead (terminal : Terminal (C := C) (P := P) (n := n) (X := X)) :
    BornRead (C := C) (P := P) (n := n) (X := X) where
  law p := Quantum.law (terminal p.tape p.transcript p.control) p.state
  effect tape t c x := effect (terminal tape t c) x
  atom p x := PrivateRootTrial.law_effect (terminal p.tape p.transcript p.control) p.state x

private theorem route_law (abort : X) {terminal : Terminal (C := C) (P := P) (n := n) (X := X)}
    {B : BornRead (C := C) (P := P) (n := n) (X := X)} (agrees : Matches terminal B)
    (tape : Bits (P.receiverCoins n)) (dest : Option (Transcript × C.Control)) (s : State C.memory) :
    Quantum.law (route abort terminal tape dest) s =
      B.run abort (dest.map fun (t,c) => ⟨tape,t,c,s⟩) := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PrivateRootTrial.law_effect,route_matches agrees]
  rcases dest with _ | ⟨t,c⟩
  · by_cases h : x = abort <;> simp [BornRead.run,PMF.pure_apply,h,OpeningHybrid.born,s.normalized]
  · exact (B.atom ⟨tape,t,c,s⟩ x).symm

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (R : PublicStop.Rule) (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Protocol := R.protocol (A I f).copies.protocol

variable (i : Fin ((A I f).copies.count n)) (abort : X)
  (terminal : Terminal (C := C) (P := Protocol I f R) (n := n) (X := X))

private abbrev digest := answerAt (A I f) n i
private abbrev tailStart := digest I f n i + 1
private abbrev tailLen := (Protocol I f R).rounds n - tailStart I f n i

/-- Compile the native digest and suffix on the actual register left after
the mask send, retaining the terminal instrument's full outcome type. -/
def instrument (tape : Tape (A I f) n) (t : Transcript) (mask : Message) (c : C.Control) :
    Instrument X C.memory :=
  let tail := beforeSuffix abort (R.valid n) (tailStart I f n i) (tailLen I f R n i) terminal
  route abort (before abort (R.valid n) tail (digest I f n i)) tape
    (destination (C := C) (P := Protocol I f R) (n := n) (R.valid n) tape t (some (mask,c)))

variable (D : Recording C)

private theorem destination_eq (tape : Tape (A I f) n) (m : Saved D) :
    (destination (C := C) (P := Protocol I f R) (n := n) (R.valid n) tape m.transcript
      (some (m.emission.digest,m.emission.control))).map
      (fun (t,c) => (⟨tape,t,c,m.emission.state⟩ : Position C (Protocol I f R) n)) =
      (complete D (A I f) n R tape (some m)).map fun p => ⟨tape,p.transcript,p.control,p.state⟩ := by
  let t := m.transcript ++ [(m.emission.digest,(Protocol I f R).reply n tape m.transcript m.emission.digest)]
  by_cases pass : R.valid n t = true <;> simp [destination,complete,answer,wire,t,pass]

/-- Read the composed Kraus instrument or run the unfiltered native sender
and then read the supplied terminal instrument. The laws agree including
the abort atom. The digest emitter premise specifies the physical send. -/
theorem instrument_law (tape : Tape (A I f) n) (m : Saved D)
    (idle : ∀ p : Row D, emit D (digest I f n i) p =
      ((C.send (digest I f n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    Quantum.law (instrument I f R n i abort terminal tape m.transcript m.emission.digest m.emission.control)
      m.emission.state = (OrderedFresh.unfilteredTerminal I f D R n i tape (some m)).bind
        ((bornRead terminal).run abort) := by
  let B := bornRead terminal
  have agrees : Matches terminal B := fun _ _ _ _ => rfl
  have afterDigest := before_matches
    (beforeSuffix_matches agrees abort (R.valid n) (tailStart I f n i) (tailLen I f R n i))
    abort (R.valid n) (digest I f n i)
  erw [instrument,route_law abort afterDigest,destination_eq I f R n D tape m]
  unfold OrderedFresh.unfilteredTerminal
  cases accepted : complete D (A I f) n R tape (some m) with
  | none => simp [BornRead.run,PMF.pure_bind]
  | some p =>
    simp only [Option.map_some,BornRead.run,BornRead.before]
    rw [← OwfCommit.ContinuationTrial.digestStep I f D R n i tape p (idle p),PMF.bind_map,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext out
    exact ContinuationTrial.beforeSuffix_run (A I f) R n abort (tailStart I f n i) (tailLen I f R n i) B _

end
end OwfCommit.HeavyPostMask
