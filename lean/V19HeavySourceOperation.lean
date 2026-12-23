import V19HeavyPreparation

/-! Install the one-call preparation as the recorder's actual unitary
and measure a single selected index and fingerprint on its output. -/
namespace OwfCommit.V19HeavySourceOperation

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open V19PrivateStopping SourceStopExecution SourceStopExecution.Recorder V19HeavyValidOpenings
open scoped Classical
noncomputable section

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
private abbrev J := V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i t ctrl
local notation "J₀" => J I f C n normal factory positive L negate blank W i t ctrl
local notation "dim₀" => (C.memory * InstrumentDilation.workspace J₀)
private abbrev sites := V19ProtectedMiss.sitesAt I f n
private abbrev ix := V19ProtectedMiss.indicesAt n
private abbrev seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b

variable (b : ℕ) {padded estimates : ℕ}

/-- Estimate and repair are supplied on the common space. The preparation
and physical fingerprint read are specified here by the native protocol. -/
def operations (est : Instrument (Option (Fin estimates)) dim₀)
    (fixState : Fin estimates → Fin padded → Fin (seeds (d := d) n b) →
      Record (ix n) (2^b) → Instrument Bool dim₀) :
    Operations (sites I f n) padded dim₀ estimates (seeds (d := d) n b) (ix n) (2^b) (Bits (d n)) where
  estimate := est
  lookahead := V19TrialDilation.forward J₀
  accepted := basisAccepted I f n J₀ id
  index := basisIndex I f n J₀ id
  image := basisImage I f n J₀ id
  fingerprint := V19LoggedFingerprint.fingerprint (d n) b
  heavy := fun _ _ => ∅
  repair := fixState


private def mark (seed : Fin (seeds (d := d) n b)) :
    Option (Fin (ix n) × Bits (d n)) → Record (ix n) (2^b) :=
  Option.map fun (z,y) => (z,V19LoggedFingerprint.fingerprint (d n) b seed y)

private theorem mark_if {X Y Z : Type} (u : X → Z) (v : Y) (x : X) (flag : Bool) :
    (if flag then some (v,u x) else none) =
      (if flag then some (v,x) else none).map (fun (v,x) => (v,u x)) := by cases flag <;> rfl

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

set_option maxHeartbeats 1800000 in
/-- On a freshly initialized slot, the recorder measures only the chosen
index and fingerprint. The right-hand side evaluates the same pair on the
guarded continuation from the same reached sender row. -/
theorem read_law (c : Comp I f n) (p : Row (D₀ c))
    (live : some p ∈ (V19HeavyCutLaw.sourceLaw I f C n normal prefixOps init observer c i (W := W)).support)
    (estimateOp : Instrument (Option (Fin estimates)) (C.memory * InstrumentDilation.workspace (V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.transcript p.control)))
    (repairOp : Fin estimates → Fin padded → Fin (seeds (d := d) n b) →
      Record (ix n) (2^b) → Instrument Bool (C.memory * InstrumentDilation.workspace (V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.transcript p.control)))
    (site : Fin (sites I f n)) (pad : sites I f n ≤ padded) (g : Fin (seeds (d := d) n b)) :
    let J := V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.transcript p.control
    let R := operations I f C n normal factory positive L negate blank W i p.transcript p.control b estimateOp repairOp
    Quantum.law (Quantum.measure (R.read ⟨site.val,site.isLt.trans_le pad⟩ g))
      (Quantum.rotate R.lookahead (V19HeavyBasisLaw.initialized J p.state)) =
      (V19HeavyCutLaw.finish I f C n normal prefixOps init observer positive L negate c i (some p)).map
        (fun r => mark (d := d) n b g (V19HeavyReportCount.observation I f n i normal r site)) := by
  dsimp only
  let J := V19HeavyPreparation.instrument I f C n normal factory positive L negate blank W i p.transcript p.control
  let R := operations I f C n normal factory positive L negate blank W i p.transcript p.control b estimateOp repairOp
  let read := basisProjected I f n J id site
  have law := V19HeavyPreparation.accepted_observation_law I f C n normal factory positive L negate blank W
    prefixOps init c i p live site
  have wire : R.read ⟨site.val,site.isLt.trans_le pad⟩ g = mark (d := d) n b g ∘ read := by
    funext k
    simp only [R,Operations.read,site.isLt,dite_eq_left]
    exact mark_if _ _ _ _
  rw [Quantum.measure_law]
  change PMF.map (R.read _ g) _ = _
  rw [wire,← PMF.map_comp]
  exact (congrArg (PMF.map (mark (d := d) n b g)) law).trans (PMF.map_comp ..)

end
end OwfCommit.V19HeavySourceOperation

