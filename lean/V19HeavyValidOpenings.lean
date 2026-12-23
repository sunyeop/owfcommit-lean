import V19HeavyFreshTrial
import V19HeavyBasisLaw

/-! A successful measured witness supplies every actual source. A common
acceptance bit therefore suffices for the physical per-site readout. -/
namespace OwfCommit.V19HeavyValidOpenings

open ClassicalInteraction NativeSenderOpening ProverInstruments V19PublicKey
open V19PrivateStopping V19OrderedArrival V19SampledWitness V19HeavySourceContinuation
open V19HeavyFreshTrial SourceStopExecution
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (n : ℕ)

private abbrev A := V19Grid.schedule I.wire f
private abbrev Site := Fin (V19ProtectedMiss.sitesAt I f n)
private abbrev Ix := Fin (V19ProtectedMiss.indicesAt n)
private abbrev Value := Ix n × Bits n

/-- The record has either aborted or contains a value at every slot. -/
def Complete (x : Opened I f n) : Prop :=
  x = none ∨ ∃ read : Site I f n → Value n, x = some (fun site => some (read site))

/-- One global check for the retained report and all its real slots. -/
def accepted (x : Opened I f n) : Bool :=
  x.any fun read => decide (∀ site, (read site).isSome = true)

private def valueAt (x : Opened I f n) (site : Site I f n) : Value n :=
  (x.bind fun read => read site).getD (⟨0,by
    change 0 < 2 ^ V19Parameters.output n 0
    positivity⟩, fun _ => false)

/-- The index decoder is total, including on blank or aborted paths. -/
def index (x : Opened I f n) (site : Site I f n) : Ix n :=
  (valueAt I f n x site).1

/-- The image uses the same preimage as the index decoder's report. -/
def image (x : Opened I f n) (site : Site I f n) : Bits (d n) :=
  f n (valueAt I f n x site).2

def projected (x : Opened I f n) (site : Site I f n) : Option (Ix n × Bits (d n)) :=
  if accepted I f n x then some (index I f n x site,image I f n x site) else none

theorem projected_of_complete {x : Opened I f n} (complete : Complete I f n x) :
    ∀ site, projected I f n x site = V19HeavyFreshTrial.observation I f n x site := by
  rcases complete with rfl | ⟨read,rfl⟩
  · intro site; rfl
  · intro site; simp [projected,accepted,index,image,valueAt,V19HeavyFreshTrial.observation]

section Basis

variable {X : Type} [Fintype X] {m : ℕ} (J : Instrument X m) (decode : X → Opened I f n)
private abbrev Coord := Fin (m * InstrumentDilation.workspace J)

/-- The initialized blank label is decoded as an abort. -/
def basisOpened (j : Coord J) : Opened I f n :=
  (V19TrialDilation.readLabel J j).bind decode

def basisAccepted (j : Coord J) : Bool := accepted I f n (basisOpened I f n J decode j)

def basisIndex (site : Site I f n) (j : Coord J) : Ix n := index I f n (basisOpened I f n J decode j) site

def basisImage (site : Site I f n) (j : Coord J) : Bits (d n) := image I f n (basisOpened I f n J decode j) site

def basisProjected (site : Site I f n) (j : Coord J) : Option (Ix n × Bits (d n)) :=
  if basisAccepted I f n J decode j then some (basisIndex I f n J decode site j,basisImage I f n J decode site j) else none

@[simp] theorem basisOpened_record (k : Fin m) (x : X) (a : Fin (J.rank x)) :
    basisOpened I f n J decode (InstrumentDilation.coordinate J (k,some ⟨x,a⟩)) = decode x := by
  simp [basisOpened]

/-- A supported initialized basis outcome reads the one finite label
that the actual instrument produced, with all sites checked together. -/
theorem basis_projection (ρ : State m)
    (complete : ∀ x ∈ (Quantum.law J ρ).support, Complete I f n (decode x))
    {j : Coord J}
    (live : j ∈ (Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
      (V19HeavyBasisLaw.initialized J ρ))).support) :
    ∀ site, basisProjected I f n J decode site j =
      V19HeavyFreshTrial.observation I f n (basisOpened I f n J decode j) site := by
  have label : V19TrialDilation.readLabel J j ∈
      ((Quantum.basis (Quantum.rotate (V19TrialDilation.forward J)
        (V19HeavyBasisLaw.initialized J ρ))).map (V19TrialDilation.readLabel J)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨j,live,rfl⟩
  rw [V19HeavyBasisLaw.measure_forward J ρ] at label
  obtain ⟨x,seen,read⟩ := (PMF.mem_support_map_iff _ _ _).mp label
  intro site
  change projected I f n (basisOpened I f n J decode j) site = _
  apply projected_of_complete
  simpa only [basisOpened,← read,Option.bind_some] using complete x seen

end Basis

variable {C : Circuit} (R : PublicStop.Rule)
  (i : Fin ((A I f).copies.count n)) (normal : (A I f).normal n = true)
  (positive : 1 ≤ n)

/-- From the same checked report, all chronological source tags exist
and their job identifiers pass the native slot checks. -/
theorem encode_complete {q : Report C (F.width n)} (valid : Valid I f C R n i positive q)
    {t : Transcript} {mask : Message} (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    ∃ read : Site I f n → Value n,
      encode I f n i normal (some q) = some (fun site => some (read site)) := by
  let encoded := encode I f n i normal (some q)
  refine ⟨valueAt I f n encoded, ?_⟩
  change some _ = some _
  apply congrArg some
  funext site
  let job := V19HeavyReportCount.slotJob I f n i normal site
  have scheduled : _ = some (job.1,job.2) := V19HeavyReportCount.slotJob_at I f n i normal site
  obtain ⟨z,x,r,tag,_⟩ := tagAt_checked I f R n i normal positive valid scheduled clock extended
  simp [encoded,encode,valueAt,tag,job]

theorem accepted_encode {q : Report C (F.width n)} (valid : Valid I f C R n i positive q)
    {t : Transcript} {mask : Message} (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (extended : ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    accepted I f n (encode I f n i normal (some q)) = true := by
  obtain ⟨read,eq⟩ := encode_complete I f n R i normal positive valid clock extended
  rw [eq]
  simp [accepted]

/-- The same flag and total decoders realize the native observations
at once on every slot of a physically valid report. -/
theorem projected_encode (report : Option (Report C (F.width n))) {t : Transcript} {mask : Message}
    (clock : t.length = V19PreKeyExecution.boundary (A I f) n i)
    (valid : ∀ q, report = some q → Valid I f C R n i positive q)
    (extended : ∀ q, report = some q → ∃ key, (t ++ [(mask,key)]) <+: q.transcript) :
    ∀ site, projected I f n (encode I f n i normal report) site =
      V19HeavyFreshTrial.observation I f n (encode I f n i normal report) site := by
  apply projected_of_complete
  rcases report with _ | q
  · exact Or.inl rfl
  · exact Or.inr (encode_complete I f n R i normal positive (valid q rfl) clock (extended q rfl))

variable (L : V19InstrumentReflection.Implementation C) (negate : Bool) (D : Recording C)

/-- An actual fresh measured report satisfies the correspondence jointly
at all sites, including the absorbing abort. -/
theorem projected_sample (m : Saved D)
    (clock : m.transcript.length = V19PreKeyExecution.boundary (A I f) n i)
    {report : Option (Report C (F.width n))}
    (live : report ∈ (sample I f R n i normal L negate positive D m).support) :
    ∀ site, projected I f n (encode I f n i normal report) site =
      V19HeavyReportCount.observation I f n i normal report site := by
  intro site
  rw [← observation_encode I f n i normal report site]
  apply projected_encode I f n R i normal positive report (mask := m.emission.digest) clock
  · rintro q rfl
    exact sample_valid I f R n i normal L negate positive D m live
  · rintro q rfl
    exact V19SourceMiss.sample_prefix I f D R n i normal L negate positive m live

/-- Every supported physical label is either abort or a full source report. -/
theorem complete_fresh (blank : Fin C.memory) (m : Saved D)
    (idle : ∀ p : Row D,
      let j := V19BranchExecution.answerAt (A I f) n i
      emit D j p = ((C.send j p.transcript p.control).run p.state).map
        (Option.map fun (a,c,s) => ⟨a,c,s,p.memory⟩))
    (clock : m.transcript.length = V19PreKeyExecution.boundary (A I f) n i)
    {x : Opened I f n}
    (live : x ∈ (Quantum.law (fresh I f C R n i normal L negate positive blank m.transcript
      m.emission.digest m.emission.control) m.emission.state).support) :
    Complete I f n x := by
  rw [fresh_law I f R n i normal L negate positive D blank m idle] at live
  obtain ⟨report,seen,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp live
  cases report with
  | none => exact Or.inl rfl
  | some q =>
    exact Or.inr (encode_complete I f n R i normal positive
      (sample_valid I f R n i normal L negate positive D m seen) clock
      (V19SourceMiss.sample_prefix I f D R n i normal L negate positive m seen))

end
end OwfCommit.V19HeavyValidOpenings
