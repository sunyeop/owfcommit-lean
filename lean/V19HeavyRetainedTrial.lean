import V19HeavyRetainedRead
import V19HeavyStoppedRead
import V19HeavyCommonWorkspace
import V19HeavySourceOperation

/-! Joint source openings and the selected physical fingerprint at the
actual private stopping time of the cyclic recorder. -/
namespace OwfCommit.V19HeavyRetainedTrial

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open V19PrivateStopping SourceStopExecution SourceStopExecution.Recorder V19RetainedWorkspace
open V19HeavyHistoryWorkspace V19HeavyRetainedRead
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

open private OwfCommit.V19RetainedWorkspace.layout from V19RetainedWorkspace

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]
local notation "R₀" => V19Abort.rule I.wire f
local notation "Opened" => V19HeavyFreshTrial.Opened I f n


variable (i : Copy I f n) (t : Transcript) (ctrl : C.Control)
variable (J : Instrument (V19HeavyFreshTrial.Opened I f n) C.memory)

variable {T count otherPad e₀ g₀ z₀ h₀ : ℕ}
  [Nonempty (Fin g₀)] [Nonempty (Fin T)] [Nonempty (Fin otherPad)]
private abbrev Raw := V19RawSource.Raw T otherPad e₀ g₀ z₀ h₀
variable (prefixOps : Copy I f n → Transcript → C.Control →
    Operations count otherPad C.memory e₀ g₀ z₀ h₀ (Bits (d n)))
  (init : Copy I f n → Raw (T := T) (otherPad := otherPad) (e₀ := e₀) (g₀ := g₀) (z₀ := z₀) (h₀ := h₀))
local notation "observer" => (fun i t m c (_ : Raw (T := T) (otherPad := otherPad) (e₀ := e₀) (g₀ := g₀)
  (z₀ := z₀) (h₀ := h₀)) => factory i t m c)
open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
local notation "D₀" => (OwfCommit.V19HeavyCutLaw.recording I f C n normal prefixOps init observer (W := W))


variable (slots ref : ℕ) [NeZero slots]
variable {padded estimates seeds indices fingerprints sites : ℕ} {Image : Type}
variable (single : Operations sites padded (C.memory * InstrumentDilation.workspace J)
  estimates seeds indices fingerprints Image)
  (estimate : Instrument (Option (Fin estimates)) C.memory)
local notation "R" => cyclic J slots ref single estimate
local notation "project" => (Prod.fst ∘ OwfCommit.V19RetainedWorkspace.layout J slots ref 0)

variable {calls : ℕ} [Nonempty (Fin calls)] [Nonempty (Fin padded)] [Nonempty (Fin seeds)]
  (fits : calls ≤ slots) (reference : Fin ref) (initial : State C.memory)
  (out : V19SourceCapture.Capture calls padded (dim J slots ref) estimates seeds indices fingerprints)
  (seen : out ∈ (V19SourceCapture.measure (T := calls) (cyclic J slots ref single estimate) (V19HeavyHistoryWorkspace.initialized J slots ref reference initial)).support)

/-- The native continuation uses the original transcript, control and private
classical record, and the sender marginal of the stopped physical state. -/
def row (c : Comp I f n) (memory : (D₀ c).Memory) (ρ : State (dim J slots ref)) : Row (D₀ c) :=
  ⟨t,ctrl,sender J slots ref 0 ρ,memory⟩

variable (used : ℕ) (start : Memory (dim J slots ref)) (fitsWindow : used+calls ≤ slots)
  (ready : BlankWindow J slots ref used start)
  (reached : out ∈ (V19SourceCapture.measure (T := calls) (cyclic J slots ref single estimate) start).support)

include fitsWindow ready reached in
/-- With earlier copies already occupying part of the bank, the terminal call returns exactly the full tuple of native guarded
openings. Aborted estimates and aborted continuations both give no opening. -/
theorem terminal_law_window (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i t ctrl) σ)
    (c : Comp I f n) (memory : (D₀ c).Memory) :
    (match out.terminal with
    | none => PMF.pure none
    | some (_,ρ) => (Quantum.basis (Quantum.rotate (R).lookahead ρ)).map
        (fun j => (V19TrialDilation.readLabel J (project j)).join)) =
    (match out.terminal with
    | none => PMF.pure none
    | some (_,ρ) => (V19HeavyCutLaw.finish I f C n normal prefixOps init observer positive L negate c i
        (some (row I f C n normal factory W t ctrl J prefixOps init slots ref c memory ρ))).map
        (V19HeavyFreshTrial.encode I f n i normal)) := by
  cases term : out.terminal with
  | none => rfl
  | some u =>
    obtain ⟨e,ρ⟩ := u
    let p := row I f C n normal factory W t ctrl J prefixOps init slots ref c memory ρ
    let decode (k : Fin (C.memory * InstrumentDilation.workspace J)) := (V19TrialDilation.readLabel J k).join
    have obs := V19HeavyStoppedRead.read_window J slots ref single estimate decode used start fitsWindow ready reached term
    refine obs.trans ?_
    change PMF.map (Option.join ∘ V19TrialDilation.readLabel J) _ = _
    rw [← PMF.map_comp,V19HeavyBasisLaw.measure_forward,PMF.map_comp]
    change PMF.map id (Quantum.law J p.state) = _
    rw [PMF.map_id,compiled p.state]
    exact V19HeavyPreparation.instrument_law I f C n normal factory positive L negate blank W
      prefixOps init c i p

include fits seen in
/-- The terminal fresh call returns exactly the full tuple of native guarded
openings. Aborted estimates and aborted continuations both give no opening. -/
theorem terminal_law (compiled : ∀ σ, Quantum.law J σ = Quantum.law
      (V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i t ctrl) σ)
    (c : Comp I f n) (memory : (D₀ c).Memory) :
    (match out.terminal with
    | none => PMF.pure none
    | some (_,ρ) => (Quantum.basis (Quantum.rotate (R).lookahead ρ)).map
        (fun j => (V19TrialDilation.readLabel J (project j)).join)) =
    (match out.terminal with
    | none => PMF.pure none
    | some (_,ρ) => (V19HeavyCutLaw.finish I f C n normal prefixOps init observer positive L negate c i
        (some (row I f C n normal factory W t ctrl J prefixOps init slots ref c memory ρ))).map
        (V19HeavyFreshTrial.encode I f n i normal)) := by
  exact terminal_law_window I f C n normal factory positive L negate blank W i t ctrl J prefixOps init
    slots ref single estimate out 0 (V19HeavyHistoryWorkspace.initialized J slots ref reference initial)
    (by simpa using fits) (initialized_blank J slots ref reference initial) seen compiled c memory

end
end OwfCommit.V19HeavyRetainedTrial

