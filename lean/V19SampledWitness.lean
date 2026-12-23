import V19PrivateRootTrial
import V19TrialWitness

/-! Keep the witness coordinate measured on a successful native trial.
Forgetting the coordinate gives the same unconditioned word experiment. -/
namespace OwfCommit.V19SampledWitness

open NativeSenderOpening TwoPhaseCommitment V19PrivateStopping V19PublicKey
open V19SecondReadout V19ResampledTrial V19TrialWitness V19InstrumentReflection V19OrderedArrival
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev P := R.protocol (A I f).copies.protocol
private abbrev Terminal := Position C (P I f R) n
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (L : Implementation C) (negate : Bool) (positive : 1 ≤ n)

/-- Only the classical terminal transcript, control and measured values are retained. -/
structure Report (sender : Circuit) (width : ℕ) where
  transcript : Transcript
  control : sender.Control
  initialBit : Bool
  basis : Fin sender.output
  word : Bits width

private abbrev Test (p : Terminal I f C R n) := localTest C (P I f R) n p
private abbrev RowAt (p : Terminal I f C R n) := Row (A I f) R n i (Test I f C R n p)
private abbrev gates (p : Terminal I f C R n) :=
  (ofUnitary C (P I f R) n p negate (L.implement p.transcript p.control) (L.initialized p.transcript p.control)).gates

private def tag (p : Terminal I f C R n) (row : RowAt I f C R n i p)
    (out : Option (Bool × Fin (Row.space (gates I f C R n L negate p)))) :
    Option (Report C (F.width n)) :=
  out.bind fun ⟨b,j⟩ => (V19UnlistedOpening.publicWord row positive).map fun w =>
    ⟨p.transcript,p.control,b,Row.system (gates I f C R n L negate p) j,w⟩

def sampleTerminal : Option (Terminal I f C R n) → PMF (Option (Report C (F.width n)))
  | none => PMF.pure none
  | some p => match V19SecondReadout.parse (A I f) R C n i p with
    | none => PMF.pure none
    | some row => (row.response (gates I f C R n L negate p)).map (tag I f C R n i L negate positive p row)

theorem terminal_word (p : Option (Terminal I f C R n)) :
    (sampleTerminal I f C R n i L negate positive p).map (Option.map Report.word) =
      V19ForcedCertificate.reflectedWords I f C R n i L negate positive p := by
  cases p with
  | none => simp [sampleTerminal,V19ForcedCertificate.reflectedWords,PMF.pure_map]
  | some p =>
    cases parsed : V19SecondReadout.parse (A I f) R C n i p with
    | none => simp [sampleTerminal,V19ForcedCertificate.reflectedWords,parsed,PMF.pure_map]
    | some row =>
      simp only [sampleTerminal,V19ForcedCertificate.reflectedWords,parsed,V19SenderUnlisted.wordLaw,PMF.map_comp]
      congr 1
      funext o
      cases o with
      | none => rfl
      | some o => cases read : V19UnlistedOpening.publicWord row positive <;> simp [tag,read]

/-- The recorded coordinate selects the reflected opening. The opposite sector
supplies an initial opening on that same wire and with the same first string. -/
def Valid (q : Report C (F.width n)) : Prop :=
  ∃ p : Terminal I f C R n, p.transcript = q.transcript ∧ p.control = q.control ∧
    ∃ row : RowAt I f C R n i p, V19SecondReadout.parse (A I f) R C n i p = some row ∧
    ∃ (w v : Message) (O : row.Checked (!q.initialBit) w) (B : row.Checked q.initialBit v),
      (A I f).copies.copyWitness n (C.witness q.transcript q.control q.basis) i = some w ∧
      q.word = NativeTrialCoupling.castWord (V19Grid.inputWidth I.wire f n positive) O.σ ∧ O.σ = B.σ ∧
      ∃ first, ((A I f).setup n).recordedFirst (Row.code (A := A I f) (n := n) (i := i)) row.wire = some (O.σ,first) ∧
        ∀ path y x, SourceLeaf O.tree path y x →
          ∃ preimage : Bits n, x = V19Parameters.pad (V19Parameters.inputWidth n (d n)) preimage ∧
            y = V19Parameters.pad (V19Parameters.inputWidth n (d n)) (f n preimage) ∧
            firstImageAt path ((Row.code (A := A I f) (n := n) (i := i)).firstProof first) = some y

theorem terminal_valid (p : Option (Terminal I f C R n)) {q : Report C (F.width n)}
    (live : some q ∈ (sampleTerminal I f C R n i L negate positive p).support) :
    Valid I f C R n i positive q := by
  cases p with
  | none => simp [sampleTerminal] at live
  | some p =>
    cases hdr : V19SecondReadout.parse (A I f) R C n i p with
    | none => simp [sampleTerminal,hdr] at live
    | some row =>
      simp only [sampleTerminal,hdr] at live
      obtain ⟨out,seen,reported⟩ := (PMF.mem_support_map_iff _ _ _).mp live
      rcases out with _ | ⟨b,j⟩
      · cases reported
      · obtain ⟨w,v,O,B,measured,firstWord,same⟩ := row.response_checked (gates I f C R n L negate p) seen
        have word := V19UnlistedOpening.checked_word row positive O
        simp only [tag,Option.bind_some,word,Option.map_some,Option.some.injEq] at reported
        subst q
        obtain ⟨first,opening,tree⟩ := O.first row
        refine ⟨p,rfl,rfl,row,hdr,w,v,O,B,measured,rfl,same,first,opening,?_⟩
        intro path y x leaf
        obtain ⟨⟨source,hx,hy⟩,_⟩ := checked_source_preimage row positive O leaf
        exact ⟨source,hx,hy,tree ▸ leaf.firstImage⟩

variable {C} (D : Recording C) (m : Saved D)

private abbrev suffix (key : Index.Keys F n) (second : SecondTape I f n i normal) (later : LaterTape I f n i) :=
  V19OrderedFresh.unfilteredTerminal I f D R n i (keyTape I f n i normal key second later) (some m)

def sample : PMF (Option (Report C (F.width n))) :=
  (Index.keys F n).bind fun key => (PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
    (PMF.uniformOfFintype (LaterTape I f n i)).bind fun later =>
      (suffix I f R n i normal D m key second later).bind (sampleTerminal I f C R n i L negate positive)

/-- Keeping the coordinate and its transcript is only a refinement of the
native trial: every raw word atom, including failure, keeps its original mass. -/
theorem sample_word
    (idle : ∀ p : V19PrivateStopping.Row D, emit D (V19BranchExecution.answerAt (A I f) n i) p =
      ((C.send (V19BranchExecution.answerAt (A I f) n i) p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩)) :
    (sample I f R n i normal L negate positive D m).map (Option.map Report.word) =
      SourceStopExecution.Quantum.law (V19PrivateRootTrial.instrument I f C R n i normal L negate positive
        m.transcript m.emission.digest m.emission.control) m.emission.state := by
  rw [V19PrivateRootTrial.instrument_law,sample]
  simp only [PMF.map_bind,terminal_word]
  congr 1
  funext key
  congr 1
  funext second
  congr 1
  funext later
  exact (V19PrivateRootTrial.fixed_law I f R n i L negate positive D idle m _).symm

theorem sample_valid {q : Report C (F.width n)} (live : some q ∈ (sample I f R n i normal L negate positive D m).support) :
    Valid I f C R n i positive q := by
  obtain ⟨key,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨second,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨later,_,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  obtain ⟨p,_,last⟩ := (PMF.mem_support_bind_iff _ _ _).mp rest
  exact terminal_valid I f C R n i L negate positive p last

end
end OwfCommit.V19SampledWitness
