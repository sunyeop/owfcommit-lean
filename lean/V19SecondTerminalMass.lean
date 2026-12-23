import V19LookaheadWitness
import V19CausalIH

/-! A successful reflected witness can only report the public transcript
already present before the terminal measurement. Keep that terminal mass
on the original execution, including the same fresh receiver tapes. -/
namespace OwfCommit.V19SecondTerminalMass

open NativeSenderOpening ProverInstruments RecorderInstrument V19RecorderInstrument
open TwoPhaseCommitment V19PrivateStopping V19PublicKey V19OrderedArrival V19ResampledTrial
open V19SampledWitness V19CausalIH
open scoped Classical ENNReal

open private OwfCommit.V19SampledWitness.tag from V19SampledWitness

noncomputable section

def mass {X : Type} (μ : PMF X) (test : X → Bool) : ℝ≥0∞ := (μ.map test) true

private theorem bind_mass {A B : Type} (μ : PMF A) (next : A → PMF B) (test : B → Bool) :
    mass (μ.bind next) test = expect μ (fun x => mass (next x) test) := by
  rw [mass,PMF.map_bind,PMF.bind_apply]
  rfl

private theorem bind_mass_le {A B C : Type} (μ : PMF A) (a : A → PMF B) (b : A → PMF C)
    (ta : B → Bool) (tb : C → Bool) (h : ∀ x, mass (a x) ta ≤ mass (b x) tb) :
    mass (μ.bind a) ta ≤ mass (μ.bind b) tb := by
  rw [bind_mass,bind_mass]
  exact expect_mono μ h

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Terminal := Position C (R.protocol (A I f).copies.protocol) n
variable (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)

def reportTest (test : Transcript → Bool) : Option (Report C (F.width n)) → Bool :=
  fun q => q.elim false (fun q => test q.transcript)

def terminalTest (test : Transcript → Bool) : Option (Terminal I f (C := C) R n) → Bool :=
  fun p => p.elim false (fun p => test p.transcript)

/-- The selected report's public history is the history of its actual
terminal input. The reflection and the witness reader cannot change it. -/
theorem report_transcript {p : Option (Terminal I f (C := C) R n)} {q : Report C (F.width n)}
    (seen : some q ∈ (sampleTerminal I f C R n i L negate positive p).support) :
    ∃ q₀, p = some q₀ ∧ q.transcript = q₀.transcript := by
  rcases p with _ | p
  · simp [sampleTerminal] at seen
  · cases decoded : V19SecondReadout.parse (A I f) R C n i p with
    | none => simp [sampleTerminal,decoded] at seen
    | some row =>
      simp only [sampleTerminal,decoded] at seen
      obtain ⟨out,_,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
      rcases out with _ | ⟨b,j⟩
      · cases eq
      · cases word : V19UnlistedOpening.publicWord row positive with
        | none => simp [OwfCommit.V19SampledWitness.tag,word] at eq
        | some w =>
          simp only [OwfCommit.V19SampledWitness.tag,Option.bind_some,word,Option.map_some] at eq
          cases eq
          exact ⟨p,rfl,rfl⟩

private theorem terminal_atom_le (test : Transcript → Bool) (p : Option (Terminal I f (C := C) R n)) :
    mass (sampleTerminal I f C R n i L negate positive p) (reportTest (F := F) (C := C) n test) ≤
      if terminalTest I f (C := C) R n test p then 1 else 0 := by
  by_cases yes : terminalTest I f (C := C) R n test p = true
  · simpa only [mass,yes,ite_true] using PMF.coe_le_one
      ((sampleTerminal I f C R n i L negate positive p).map (reportTest (F := F) (C := C) n test)) true
  · rw [ite_eq_right yes]
    change ((sampleTerminal I f C R n i L negate positive p).map (reportTest (F := F) (C := C) n test)) true ≤ 0
    apply le_of_eq
    apply (PMF.apply_eq_zero_iff _ _).mpr
    intro seen
    obtain ⟨q,live,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
    rcases q with _ | q
    · cases eq
    · obtain ⟨q₀,rfl,same⟩ := report_transcript I f R n i L negate positive live
      apply yes
      change test q.transcript = true at eq
      change test q₀.transcript = true
      rwa [← same]

open V19KeyInjection in
/-- Fix the exact receiver tape, and run the same unfiltered terminal.
Every successful report satisfying the test is dominated by its pre-read mass. -/
theorem fixed_tape_le (tape : Tape (A I f) n) (m : Option (Saved D)) (test : Transcript → Bool) :
    mass ((V19OrderedFresh.unfilteredTerminal I f D R n i tape m).bind
      (sampleTerminal I f C R n i L negate positive)) (reportTest (F := F) (C := C) n test) ≤
      mass (V19OrderedFresh.unfilteredTerminal I f D R n i tape m) (terminalTest I f (C := C) R n test) := by
  rw [bind_mass]
  change _ ≤ ((V19OrderedFresh.unfilteredTerminal I f D R n i tape m).map
    (terminalTest I f (C := C) R n test)) true
  rw [← expect_indicator]
  exact expect_mono _ (terminal_atom_le I f R n i L negate positive test)

/-- The true key, selected copy's second tape and later copies' tapes
are sampled as in the witness experiment. Stop before terminal readout. -/
def freshTerminal (m : Saved D) : PMF (Option (Terminal I f (C := C) R n)) :=
  (Index.keys F n).bind fun key => (PMF.uniformOfFintype (SecondTape I f n i normal)).bind fun second =>
    (PMF.uniformOfFintype (LaterTape I f n i)).bind fun later =>
      V19OrderedFresh.unfilteredTerminal I f D R n i (keyTape I f n i normal key second later) (some m)

theorem sample_le (m : Saved D) (test : Transcript → Bool) :
    mass (sample I f R n i normal L negate positive D m) (reportTest (F := F) (C := C) n test) ≤
      mass (freshTerminal I f D R n i normal m) (terminalTest I f (C := C) R n test) := by
  unfold sample freshTerminal
  apply bind_mass_le
  intro key
  apply bind_mass_le
  intro second
  apply bind_mass_le
  intro later
  exact fixed_tape_le I f D R n i L negate positive (keyTape I f n i normal key second later) (some m) test

section Lookahead

variable {Ω E : Type} [Fintype Ω] [Fintype E] (W : ℕ) [NeZero W]
  (plan : Plan Ω E (Bits (F.width n)) C.memory)
  (t : Transcript) (mask : Message) (c : C.Control) (memory : D.Memory) (ρ : State C.memory)

abbrev Stop := StoppedOutcome Ω E (Bits (F.width n)) W × State C.memory

/-- Keep the measured stopped context and run the same experiment up to,
but before, the branch-two terminal witness readout. -/
def beforeRead : PMF (Stop (Ω := Ω) (E := E) (F := F) (C := C) n W × Option (Terminal I f (C := C) R n)) :=
  (measured (plan.liveStopped W) ρ).bind fun z =>
    (freshTerminal I f D R n i normal ⟨t,⟨mask,c,z.2,memory⟩⟩).map (fun p => (z,p))

/-- The domination also holds for a transcript test chosen from the
stopped context before the fresh continuation starts. -/
theorem lookahead_with_le (test : Stop (Ω := Ω) (E := E) (F := F) (C := C) n W → Transcript → Bool) :
    mass (V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask c memory ρ)
      (fun z => reportTest (F := F) (C := C) n (test z.1) z.2) ≤
      mass (beforeRead I f D R n i normal W plan t mask c memory ρ)
        (fun z => terminalTest I f (C := C) R n (test z.1) z.2) := by
  unfold V19LookaheadWitness.experiment beforeRead
  apply bind_mass_le
  intro z
  simp only [mass,PMF.map_comp]
  exact sample_le I f D R n i normal L negate positive ⟨t,⟨mask,c,z.2,memory⟩⟩ (test z)

/-- In particular, any first- and second-transcript predicates can be
tested together on the full public transcript. -/
theorem lookahead_predicate_le (test : Transcript → Prop) :
    ((V19LookaheadWitness.experiment I f D R n i normal L negate positive W plan t mask c memory ρ).map
      (fun z => decide (∃ q, z.2 = some q ∧ test q.transcript))) true ≤
      ((beforeRead I f D R n i normal W plan t mask c memory ρ).map
        (fun z => decide (∃ p, z.2 = some p ∧ test p.transcript))) true := by
  have left : (fun z : Stop (Ω := Ω) (E := E) (F := F) (C := C) n W × Option (Report C (F.width n)) =>
      decide (∃ q, z.2 = some q ∧ test q.transcript)) =
      (fun z => reportTest (F := F) (C := C) n (fun t => decide (test t)) z.2) := by
    funext z
    rcases z with ⟨_,_ | q⟩ <;> simp [reportTest]
  have right : (fun z : Stop (Ω := Ω) (E := E) (F := F) (C := C) n W × Option (Terminal I f (C := C) R n) =>
      decide (∃ p, z.2 = some p ∧ test p.transcript)) =
      (fun z => terminalTest I f (C := C) R n (fun t => decide (test t)) z.2) := by
    funext z
    rcases z with ⟨_,_ | p⟩ <;> simp [terminalTest]
  rw [left,right]
  exact lookahead_with_le I f D R n i normal L negate positive W plan t mask c memory ρ
    (fun _ t => decide (test t))

end Lookahead
end
end OwfCommit.V19SecondTerminalMass
