import OwfCommit.Hashing.InteractiveHashing
import OwfCommit.Extraction.NativeSourcePair
import OwfCommit.Extraction.SourceExtraction

/-!
# Adaptive interactive hashing at a selected source

Sampling the rows in advance and revealing each at its pivot gives the same law as drawing
fresh suffixes during the interaction. The pair experiment keeps a coarse first record and a
full final opening, preserving the recorder's success probability.
-/
namespace OwfCommit.NativeIHSource

open InteractiveHashing ClassicalInteraction
open SourceStopExecution SourceStopExecution.Recorder NativeSourcePair
open scoped Classical ENNReal
noncomputable section

/-- A sender receives only the current classical row. Its private state
may include the transcript and all retained quantum registers. -/
structure Sender (State : Type) where
  reply : ℕ → State → Message → PMF (Option (Message × State))

namespace Sender

variable {State : Type}

def bit (S : Sender State) (position : ℕ) (s : State) (row : Message) :
    PMF (Option (Bool × State)) :=
  (S.reply position s row).map fun
    | some ([b],s') => some (b,s')
    | _ => none

/-- Run a fresh fair suffix at each pivot. The sender never receives the
future rows, and malformed replies terminate this run. -/
def run (S : Sender State) : (m k position : ℕ) → State →
    PMF (Option (PublicTranscript m k × State))
  | 0, _, _, s => PMF.pure (some ((),s))
  | m+1, k, position, s =>
    (PMF.uniformOfFintype (Bits (k+m))).bind fun row =>
      (S.bit position s (encodeRow position row)).bind fun
        | none => PMF.pure none
        | some (b,s') => (run S m k (position+1) s').map
            (Option.map fun p => (((row,b),p.1),p.2))

/-- Classical-message realization using the original measured instrument
and posterior on each valid response. The public control sees the saved wire. -/
def quantum {d : ℕ}
    (step : ℕ → Transcript → Message → Instrument (Option Bool) d) :
    Sender (Transcript × ProverInstruments.State d) where
  reply position s row :=
    let I := step position s.1 row
    (Quantum.law I s.2).map fun
      | none => none
      | some b => some ([b],s.1 ++ [([b],row)],Quantum.posterior I s.2 (some b))

end Sender

/-- The honest receiver's complete row tape is a product of independent
uniform suffix distributions. -/
def uniformRows (k : ℕ) : (m : ℕ) → PMF (Rows m k)
  | 0 => PMF.pure ()
  | m+1 => (PMF.uniformOfFintype (Bits (k+m))).bind fun row =>
      (uniformRows k m).map (row, ·)

def Sender.replay {State : Type} (S : Sender State) :
    (m k position : ℕ) → Rows m k → State → PMF (Option (PublicTranscript m k × State))
  | 0, _, _, _, s => PMF.pure (some ((),s))
  | m+1, k, position, (row,tail), s =>
    (S.bit position s (encodeRow position row)).bind fun
      | none => PMF.pure none
      | some (b,s') => (replay S m k (position+1) tail s').map
          (Option.map fun p => (((row,b),p.1),p.2))

/-- Pre-sampling all the receiver coins, and revealing each row only at
its pivot, gives exactly the adaptive fresh-row experiment. -/
theorem Sender.run_eq_replay {State : Type} (S : Sender State) (m k position : ℕ) (s : State) :
    S.run m k position s = (uniformRows k m).bind fun rows => S.replay m k position rows s := by
  induction m generalizing position s with
  | zero => simp [Sender.run, uniformRows, Sender.replay]
  | succ m ih =>
    rw [Sender.run, uniformRows, PMF.bind_bind]
    congr 1
    funext row
    erw [PMF.bind_map (uniformRows k m) (fun tail => ((row,tail) : Rows (m+1) k))
      (fun rows => S.replay (m+1) k position rows s)]
    simp only [Function.comp_def, Sender.replay]
    erw [PMF.bind_comm (uniformRows k m) (S.bit position s (encodeRow position row))]
    congr 1
    funext answer
    rcases answer with _ | ⟨b,s'⟩
    · simp only [PMF.bind_const]
    · let tag : Option (PublicTranscript m k × State) → Option (PublicTranscript (m+1) k × State) :=
        Option.map fun p => (((row,b),p.1),p.2)
      change (S.run m k (position+1) s').map tag =
        (uniformRows k m).bind fun rows => (S.replay m k (position+1) rows s').map tag
      exact (congrArg (PMF.map tag) (ih (position+1) s')).trans (PMF.map_bind _ _ _)

section Labels

private def seedBit {s : ℕ} (a : Bits s) (i : ℕ) : Bool :=
  if hi : i < s then a ⟨i,hi⟩ else false

/-- Affine Toeplitz hashing on the padded seed. The diagonals are ordered
from index `1-u` through `a-1`, followed by the translation bits. -/
def matrixHash {u a s : ℕ} (seed : Bits s) (y : Bits u) : Bits a := fun i =>
  (innerProduct (fun j => seedBit seed (i.val + (u-1-j.val))) y).xor
    (seedBit seed (u+a-1+i.val))

/-- Public context, including the padded hash width and heavy-image set.
Extra seed bits beyond the Toeplitz matrix and translation are ignored. -/
structure Format (Θ : Type) (u q seeds fingerprints : ℕ) where
  width : Θ → ℕ
  width_le : ∀ θ, width θ ≤ q
  seed_fit : ∀ θ, 0 < width θ → u + 2 * width θ - 1 ≤ q - width θ
  heavy : Θ → Finset (Bits u)
  fingerprint : Θ → Fin seeds → Bits u → Fin fingerprints
  hash : (θ : Θ) → Bits (q - width θ) → Bits u → Bits (width θ) :=
    fun _ seed y => matrixHash seed y

/-- The manuscript's common `7u`-bit padding fits every hash width at
most `2u`, including the empty hash. -/
def Format.padded {Θ : Type} {u seeds fingerprints : ℕ} (width : Θ → ℕ)
    (bound : ∀ θ, width θ ≤ 2*u) (heavy : Θ → Finset (Bits u))
    (fingerprint : Θ → Fin seeds → Bits u → Fin fingerprints) :
    Format Θ u (7*u) seeds fingerprints where
  width := width
  width_le θ := by have := bound θ; omega
  seed_fit θ _ := by have := bound θ; omega
  heavy := heavy
  fingerprint := fingerprint

namespace Format

variable {Θ : Type} {u q seeds fingerprints : ℕ} (F : Format Θ u q seeds fingerprints)

abbrev Seed (θ : Θ) := Bits (q - F.width θ)
abbrev Tag (θ : Θ) := Bits (F.width θ)

/-- Every matrix and translation coordinate lies in the prescribed seed
block whenever a row exists. -/
theorem matrixSeed_fits (θ : Θ) (i : Fin (F.width θ)) :
    (∀ j : Fin u, i.val + (u-1-j.val) < q - F.width θ) ∧
      u + F.width θ - 1 + i.val < q - F.width θ := by
  have fit := F.seed_fit θ (Nat.zero_lt_of_lt i.isLt)
  have hi := i.isLt
  constructor
  · intro j
    have hj := j.isLt
    omega
  · omega

def labelSeed (θ : Θ) (v : Bits q) : F.Seed θ :=
  fun i => v ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩

def labelTag (θ : Θ) (v : Bits q) : F.Tag θ :=
  fun i => v ⟨q - F.width θ + i.val, by have := F.width_le θ; omega⟩

def join (θ : Θ) (seed : F.Seed θ) (tag : F.Tag θ) : Bits q := fun i =>
  if hi : i.val < q - F.width θ then seed ⟨i.val,hi⟩
  else tag ⟨i.val - (q - F.width θ), by have := F.width_le θ; omega⟩

def label (θ : Θ) (seed : F.Seed θ) (y : Bits u) : Bits q := F.join θ seed (F.hash θ seed y)

@[simp] theorem labelSeed_join (θ : Θ) (seed : F.Seed θ) (tag : F.Tag θ) :
    F.labelSeed θ (F.join θ seed tag) = seed := by
  funext i
  simp [labelSeed, join, i.isLt]

@[simp] theorem labelTag_join (θ : Θ) (seed : F.Seed θ) (tag : F.Tag θ) :
    F.labelTag θ (F.join θ seed tag) = tag := by
  funext i
  have h : ¬ q - F.width θ + i.val < q - F.width θ := by omega
  simp [labelTag, join, h]

@[simp] theorem labelSeed_label (θ : Θ) (seed : F.Seed θ) (y : Bits u) :
    F.labelSeed θ (F.label θ seed y) = seed := F.labelSeed_join θ seed _

@[simp] theorem labelTag_label (θ : Θ) (seed : F.Seed θ) (y : Bits u) :
    F.labelTag θ (F.label θ seed y) = F.hash θ seed y := F.labelTag_join θ seed _

/-- The compatible heavy-image list `H_{θ,v}` uses only an encoded label
and the fixed context. No IH transcript is an argument to this definition. -/
def compatible (θ : Θ) (v : Bits q) : Finset (Bits u) :=
  (F.heavy θ).filter fun y => F.hash θ (F.labelSeed θ v) y = F.labelTag θ v

abbrev Observation (Θ : Type) (seeds fingerprints : ℕ) :=
  Θ × Fin seeds × Fin fingerprints

def Good (v : Bits q) (y : Observation Θ seeds fingerprints) : Prop :=
  y.2.2 ∈ (F.compatible y.1 v).image (F.fingerprint y.1 y.2.1)

theorem mem_compatible_label (θ : Θ) (seed : F.Seed θ) (x y : Bits u) :
    y ∈ F.compatible θ (F.label θ seed x) ↔
      y ∈ F.heavy θ ∧ F.hash θ seed y = F.hash θ seed x := by
  simp [compatible]

end Format
end Labels

section SourceLabel

variable {Θ : Type} {u m k seeds fingerprints indices : ℕ}
  (F : Format Θ u (k+m) seeds fingerprints)

def lookupIndex (index : Fin indices ≃ Bits k) (τ : PublicTranscript m k) (z : Fin indices) :
    Bits (k+m) := lookup τ (index z)

theorem lookupIndex_injective (index : Fin indices ≃ Bits k) (τ : PublicTranscript m k) :
    Function.Injective (lookupIndex index τ) :=
  (lookup_injective τ).comp index.injective

def checkSource (θ : Θ) (index : Fin indices ≃ Bits k) (τ : PublicTranscript m k)
    (z : Fin indices) (seed : F.Seed θ) (y : Bits u) : Bool :=
  decide (lookupIndex index τ z = F.label θ seed y)

theorem checkSource_wire (θ : Θ) (index : Fin indices ≃ Bits k) (τ : PublicTranscript m k)
    (z : Fin indices) (seed : F.Seed θ) (y : Bits u) :
    checkSource F θ index τ z seed y = true ↔
      verifyWireLabel m k (encodeFrom 0 τ) (List.ofFn (index z))
        (List.ofFn (F.label θ seed y)) = true := by
  simp [checkSource, lookupIndex, verifyWireLabel]
  exact ⟨of_decide_eq_true,decide_eq_true⟩

variable {sites padded d estimates : ℕ}

/-- The measured basis layout decodes the source seed from a full
opening, without reading it during the earlier coarse cycles. -/
structure Ready (θ : Θ) where
  base : Operations sites padded d estimates seeds indices fingerprints (Bits u)
  start : Memory d
  sourceSeed : Fin d → F.Seed θ

namespace Ready

variable {F} {θ : Θ} (B : Ready (sites := sites) (padded := padded) (estimates := estimates)
  (d := d) (indices := indices) F θ)

/-- The native source check uses the serialized IH equation. The heavy table
at the fixed site is generated from the public label, and is used only by
the analysis. -/
def operationsAt (c : Fin sites) (index : Fin indices ≃ Bits k) (τ : PublicTranscript m k) :
    Operations sites padded d estimates seeds indices fingerprints (Bits u) :=
  { B.base with
    accepted := fun w => B.base.accepted w && checkSource F θ index τ (B.base.index c w)
      (B.sourceSeed w) (B.base.image c w)
    heavy := fun site z =>
      if site = c then F.compatible θ (lookupIndex index τ z) else B.base.heavy site z
    fingerprint := F.fingerprint θ }

theorem goodAt (c : Fin sites) (index : Fin indices ≃ Bits k) (τ : PublicTranscript m k)
    (z : Fin indices) (obs : Fin seeds × Fin fingerprints) :
    F.Good (lookupIndex index τ z) (θ,obs.1,obs.2) ↔
      NativeSourcePair.good (B.operationsAt c index τ) c z obs := by
  simp [operationsAt, NativeSourcePair.good, Format.Good]

theorem acceptedAt_wire (c : Fin sites) (index : Fin indices ≃ Bits k)
    (τ : PublicTranscript m k) (w : Fin d) (accept : (B.operationsAt c index τ).accepted w = true) :
    verifyWireLabel m k (encodeFrom 0 τ) (List.ofFn (index (B.base.index c w)))
      (List.ofFn (F.label θ (B.sourceSeed w) (B.base.image c w))) = true := by
  have h := (Bool.and_eq_true_iff.mp accept).2
  exact (checkSource_wire F θ index τ _ _ _).mp h

end Ready
end SourceLabel

section Selection

/-- Select the ordered recording slots and one real source. The remaining
source selections receive their original independent coins. -/
structure Choice (T sites padded : ℕ) where
  slots : Fin T × Fin T
  ordered : slots.1 < slots.2
  source : Fin padded
  real : source.val < sites
  tape : Fin T → Fin padded

def Choice.site {T sites padded : ℕ} (c : Choice T sites padded) : Fin sites :=
  ⟨c.source.val,c.real⟩

def Choice.schedule {T sites padded : ℕ} (c : Choice T sites padded) : Fin T → Fin padded :=
  force c.tape c.slots.1 c.slots.2 c.source

theorem Choice.schedule_first {T sites padded : ℕ} (c : Choice T sites padded) :
    c.schedule c.slots.1 = c.source := by
  simp [Choice.schedule, force, Function.update_of_ne (ne_of_lt c.ordered)]

theorem Choice.schedule_last {T sites padded : ℕ} (c : Choice T sites padded) :
    c.schedule c.slots.2 = c.source := by
  simp [Choice.schedule, force]

def sampleChoice (T sites padded : ℕ) [Nonempty (Fin T)] [Nonempty (Fin padded)] :
    PMF (Option (Choice T sites padded)) :=
  (PMF.uniformOfFintype (Fin T × Fin T)).bind fun ij =>
    (PMF.uniformOfFintype (Fin padded)).bind fun c =>
      if h : ij.1 < ij.2 ∧ c.val < sites then
        (PMF.uniformOfFintype (Fin T → Fin padded)).map fun tape => some ⟨ij,h.1,c,h.2,tape⟩
      else PMF.pure none

end Selection

section Program

variable {Θ State : Type} {u m k T sites padded d estimates seeds indices fingerprints : ℕ}

/-- Uniformly typed local implementations. The real prefix runs after
choosing the source, and the rest of the source commitments can be
completed privately after the selected IH conversation. -/
structure Program (Θ State : Type) (u m k T sites padded d estimates seeds indices fingerprints : ℕ) where
  format : Format Θ u (k+m) seeds fingerprints
  index : Fin indices ≃ Bits k
  prepare : Θ → Choice T sites padded → PMF (Option State)
  sender : Θ → Choice T sites padded → Sender State
  complete : (θ : Θ) → Choice T sites padded → PublicTranscript m k → State →
    PMF (Option (Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) format θ))

namespace Program

variable (P : Program Θ State u m k T sites padded d estimates seeds indices fingerprints)

abbrev Control (_ : Program Θ State u m k T sites padded d estimates seeds indices fingerprints) :=
  Θ × Choice T sites padded

/-- The single adaptive sender is controlled by the saved public context.
Its local actions cannot replace that context. -/
def controlledSender : Sender (P.Control × State) where
  reply pos input row :=
    ((P.sender input.1.1 input.1.2).reply pos input.2 row).map
      (Option.map fun q => (q.1,input.1,q.2))

variable [Nonempty (Fin T)] [Nonempty (Fin padded)]

def beforeIHAt (θ : Θ) : PMF (Option (P.Control × State)) :=
  (sampleChoice T sites padded).bind fun
    | none => PMF.pure none
    | some c => (P.prepare θ c).map (Option.map fun s => ((θ,c),s))

def beforeIH (context : PMF Θ) : PMF (Option (P.Control × State)) :=
  context.bind P.beforeIHAt

theorem beforeIH_target (context : PMF Θ) :
    (P.beforeIH context).bind (fun p => (PMF.uniformOfFintype (Bits (k+m))).map (p, ·)) =
      (PMF.uniformOfFintype (Bits (k+m))).bind (fun v => (P.beforeIH context).map (·,v)) :=
  PMF.bind_comm _ _ _

structure PairSample where
  control : P.Control
  transcript : PublicTranscript m k
  ready : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
    (indices := indices) P.format control.1
  run : FullPair d padded estimates seeds indices fingerprints

variable [Nonempty (Fin seeds)]

def PairSample.operations (s : P.PairSample) :
    Operations sites padded d estimates seeds indices fingerprints (Bits u) :=
  s.ready.operationsAt s.control.2.site P.index s.transcript

def pairAfter (control : P.Control) (τ : PublicTranscript m k)
    (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) P.format control.1) : PMF (Option P.PairSample) :=
  let c := control.2
  let R := B.operationsAt c.site P.index τ
  (pairTo R.kernel.logged (fun p _ => terminal R p.1) (B.start,[]) T c.schedule
    c.slots.1 c.slots.2).map (Option.map fun r => ⟨control,τ,B,r⟩)

def afterPrefix : Option (P.Control × State) → PMF (Option P.PairSample)
  | none => PMF.pure none
  | some prepared =>
    (P.controlledSender.run m k 0 prepared).bind fun
      | none => PMF.pure none
      | some (τ,control,s) =>
        (P.complete control.1 control.2 τ s).bind fun
          | none => PMF.pure none
          | some ready => P.pairAfter control τ ready

def jointAt (θ : Θ) : PMF (Option P.PairSample) :=
  (P.beforeIHAt θ).bind P.afterPrefix

/-- The joint pair program samples the context before any wire action,
then runs the single context-controlled classical-message sender. -/
def joint (context : PMF Θ) : PMF (Option P.PairSample) :=
  context.bind P.jointAt

theorem joint_through_prefix (context : PMF Θ) :
    P.joint context = (P.beforeIH context).bind P.afterPrefix := by
  rw [joint, beforeIH, PMF.bind_bind]
  rfl

/-- Project to the two records consumed by the extraction experiment.
The first contains only the coarse observation. The second also contains
the original full measured witness. -/
structure OpeningPair where
  context : Θ
  transcript : PublicTranscript m k
  first : Option (TerminalWitness.Record (Fin indices) (NativeSourcePair.Observation seeds fingerprints))
  last : Option (TerminalWitness.Opening (Fin indices) (Witness seeds d) ×
    NativeSourcePair.Observation seeds fingerprints)

def PairSample.openings (s : P.PairSample) : OpeningPair (Θ := Θ) (m := m) (k := k)
    (indices := indices) (seeds := seeds) (fingerprints := fingerprints) (d := d) :=
  let site := s.control.2.site
  let R := s.operations P
  ⟨s.control.1,s.transcript,coarseRecord s.run.first,
    (fullOpening R site s.run.last).map (fun o => (o,fingerprintObservation R site o.witness))⟩

def openingLaw (context : PMF Θ) :=
  (P.joint context).map (Option.map (PairSample.openings P))

/-- The CHV score uses one fixed public relation at both endpoints. -/
def OpeningPair.positive (r : OpeningPair (Θ := Θ) (m := m) (k := k) (d := d)
    (indices := indices) (seeds := seeds) (fingerprints := fingerprints)) : Prop :=
  let label := lookupIndex P.index r.transcript
  match r.first, r.last with
  | some a, some (b,obs) =>
    a.valid = true ∧ b.valid = true ∧ label a.index ≠ label b.index ∧
      P.format.Good (label a.index) (r.context,a.observed.1,a.observed.2) ∧
      P.format.Good (label b.index) (r.context,obs.1,obs.2)
  | _, _ => False

def PairSample.positive (s : P.PairSample) : Prop := (s.openings P).positive P

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] [Nonempty (Fin seeds)] in
theorem PairSample.positive_iff_native (s : P.PairSample) :
    s.positive P ↔
      pairGood (s.operations P) s.control.2.source s.run.first
        (terminalRead (s.operations P) s.control.2.source s.run.last) := by
  let label := lookupIndex P.index s.transcript
  let R := s.operations P
  let c := s.control.2
  have a := pairGood_iff_openingPair R c.source c.real label
    (lookupIndex_injective P.index s.transcript) s.run.first s.run.last
  have b := openingPair_publicGood R c.site label
    (fun v obs => P.format.Good v (s.control.1,obs.1,obs.2))
    (fun z obs => s.ready.goodAt c.site P.index s.transcript z obs) s.run.first s.run.last
  refine Iff.trans ?_ (a.trans b).symm
  dsimp only [PairSample.positive, OpeningPair.positive, PairSample.openings, R, c, label]
  cases coarseRecord s.run.first <;>
    cases fullOpening (s.operations P) s.control.2.site s.run.last <;> rfl

def score : Option P.PairSample → Bool
  | none => false
  | some s => decide (s.positive P)

def openingScore : Option (OpeningPair (Θ := Θ) (m := m) (k := k) (d := d)
      (indices := indices) (seeds := seeds) (fingerprints := fingerprints)) → Bool
  | none => false
  | some r => decide (r.positive P)

theorem score_openingLaw (context : PMF Θ) :
    (P.openingLaw context).map P.openingScore = (P.joint context).map P.score := by
  rw [openingLaw, PMF.map_comp]
  congr 1
  funext r
  cases r <;> rfl

omit [Nonempty (Fin T)] [Nonempty (Fin padded)] in
/-- For each completed IH history this is exactly the original recorder's
forced trajectory test at the already selected slots. The replacement
of the second coarse read by a full witness keeps the original score. -/
theorem pairAfter_score (control : P.Control) (τ : PublicTranscript m k)
    (B : Ready (sites := sites) (padded := padded) (d := d) (estimates := estimates)
      (indices := indices) P.format control.1) :
    let c := control.2
    let R := B.operationsAt c.site P.index τ
    ((P.pairAfter control τ B).map P.score) =
      ((R.kernel.logged.run (B.start,[]) T c.schedule).map fun out =>
        decide (SourceRecordCounting.DistinctPair
          (SourceStopExecution.trace (sites := sites) R.positive c.schedule out)
          c.slots.1 c.slots.2)) := by
  dsimp only
  let c := control.2
  let R := B.operationsAt c.site P.index τ
  let L := Logged d padded estimates seeds indices fingerprints
  let O := Outcome estimates seeds indices fingerprints
  let K := R.kernel.logged
  let test : Option (PairRun L O (Observed seeds indices fingerprints)) → Bool
    | none => false
    | some r => decide (pairGood R c.source r.first r.last)
  let full := pairTo K (fun p _ => terminal R p.1) (B.start,[]) T c.schedule c.slots.1 c.slots.2
  let projected := full.map (Option.map (PairRun.mapLast (terminalRead R c.source)))
  let recorded := (K.run (B.start,[]) T c.schedule).map (fun out => some
    (⟨K.before (B.start,[]) c.schedule out c.slots.1,out c.slots.1,
      K.before (B.start,[]) c.schedule out c.slots.2,out c.slots.2⟩ : PairRun L O O))
  have measurement (p : L) :
      (terminal R p.1).map (terminalRead R c.source) =
        (K.draw p (c.schedule c.slots.2)).map Operations.observed := by
    rw [c.schedule_last]
    exact terminal_observed R p.1 c.source
  have replaceLast := pairTo_mapLast K (fun p _ => terminal R p.1)
    (fun p j => (K.draw p j).map Operations.observed) (terminalRead R c.source)
    (B.start,[]) c.schedule c.slots.1 c.slots.2 measurement
  have coarseLast := pairTo_mapLast K K.draw
    (fun p j => (K.draw p j).map Operations.observed) Operations.observed
    (B.start,[]) c.schedule c.slots.1 c.slots.2 (fun _ => rfl)
  rw [pairTo_draw K (B.start,[]) c.schedule c.slots.1 c.slots.2 c.ordered] at coarseLast
  have same : projected = recorded.map (Option.map (PairRun.mapLast Operations.observed)) :=
    replaceLast.trans coarseLast.symm
  calc
    _ = projected.map test := by
      simp only [pairAfter, projected, full, PMF.map_comp]
      congr 1
      funext q
      cases q with
      | none => rfl
      | some q =>
        let s : P.PairSample := ⟨control,τ,B,q⟩
        exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
          (propext (s.positive_iff_native P))
    _ = (recorded.map (Option.map (PairRun.mapLast Operations.observed))).map test :=
      congrArg (PMF.map test) same
    _ = _ := by
      simp only [recorded, PMF.map_comp]
      congr 1
      funext out
      exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p))
        (propext (pairGood_iff_distinct R c.schedule out c.slots.1 c.slots.2
          c.source c.ordered c.real c.schedule_first c.schedule_last))

def pairMass (context : PMF Θ) : ℝ :=
  (((P.joint context).map P.score) true).toReal

theorem pairMass_openingLaw (context : PMF Θ) :
    P.pairMass context = (((P.openingLaw context).map P.openingScore) true).toReal := by
  rw [P.score_openingLaw, pairMass]

/-- The success parameter counts the whole experiment once, with original
context weights, aborted preparations and both selected openings. -/
theorem pairMass_context [Fintype Θ] (context : PMF Θ) :
    P.pairMass context = ∑ θ, (context θ).toReal * (((P.jointAt θ).map P.score) true).toReal := by
  rw [pairMass, joint, PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun θ _ => ENNReal.mul_ne_top (context.apply_ne_top θ)
      (((P.jointAt θ).map P.score).apply_ne_top true))]
  simp only [ENNReal.toReal_mul]

/-- The external implemented CHV bound is for this constructed sender and
joint-opening program with the common widths `k` and `k+m`. Its terminal
family is the original coarse terminal call of the implemented extractor. -/
structure CHV (context : PMF Θ) (terminal : SourceTerminalFamily) (C : ℕ+) : Prop where
  bound : ∀ ε : ℝ, 0 < ε → ε ≤ P.pairMass context →
    ε ^ 2 / ((C : ℝ) * (2 : ℝ)^k * ((k+m : ℕ) : ℝ)^2) ≤ terminal.originalMass

end Program
end Program

end
end OwfCommit.NativeIHSource
