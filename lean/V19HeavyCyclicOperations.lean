import V19HeavySharedRecorder

/-! The physical source recorder has the same memory type at every copy.
Its front-slot read uses the checked joint openings and only the selected
fingerprint. Previous slots are retained across the public prefix. -/
namespace OwfCommit.V19HeavyCyclicOperations

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument V19PublicKey
open SourceStopExecution SourceStopExecution.Recorder SourceRootReadout
open V19HeavyValidOpenings V19HeavyHistoryWorkspace V19RetainedWorkspace
open scoped Classical
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]


private abbrev sites := V19ProtectedMiss.sitesAt I f n
private abbrev ix := V19ProtectedMiss.indicesAt n
private abbrev seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b
variable (b : ℕ) {padded estimates : ℕ}

section Slot

variable (J : Instrument (V19HeavyFreshTrial.Opened I f n) C.memory)
private abbrev Local := C.memory * InstrumentDilation.workspace J
abbrev Repair (m : ℕ) := Fin estimates → Fin padded → Fin (seeds (d := d) n b) →
  Record (ix n) (2^b) → Instrument Bool m

/-- Decode the accepted opening at the chosen site; unused entries have
the same abort behavior as the one-call native recorder. The estimate in
this local record is discarded by the cyclic construction. -/
def single (repair : Repair (d := d) n b (estimates := estimates) (padded := padded) (Local I f C n J)) :
    Operations (sites I f n) padded (Local I f C n J) estimates
      (seeds (d := d) n b) (ix n) (2^b) (Bits (d n)) where
  estimate := V19TrialDilation.halt none _
  lookahead := V19TrialDilation.forward J
  accepted := basisAccepted I f n J id
  index := basisIndex I f n J id
  image := basisImage I f n J id
  fingerprint := V19LoggedFingerprint.fingerprint (d n) b
  heavy := fun _ _ => ∅
  repair := repair

end Slot

local notation "F₀" => V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W
local notation "J₀" => V19HeavySharedRecorder.instrument I f C n normal factory positive L negate blank W
local notation "anchor" => (V19HeavyCommonWorkspace.atPrefix F₀ none)

variable (slots ref : ℕ) [NeZero slots] (reference : Fin ref)
local notation "large" => (V19HeavySharedRecorder.circuit I f C n normal factory positive L negate blank W slots ref reference)

variable (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : Copy I f n → Transcript → C.Control →
    Repair (d := d) n b (estimates := estimates) (padded := padded) (C.memory *
      InstrumentDilation.workspace (V19HeavyCommonWorkspace.atPrefix
        (V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W) none)))

/-- The total operation family required by the protected interaction. The
same physical sender, estimate type and fingerprint apply to all copies. -/
def operations (i : Copy I f n) (t : Transcript) (c : C.Control) :
    Operations (sites I f n) padded (large).memory estimates (seeds (d := d) n b) (ix n) (2^b) (Bits (d n)) :=
  cyclic (J₀ i t c) slots ref (single I f C n b (J₀ i t c) (repair i t c)) (estimate i t c)

theorem fingerprint (i : Copy I f n) (t : Transcript) (c : C.Control) :
    (operations I f C n normal factory positive L negate blank W b slots ref reference estimate repair i t c).fingerprint =
      V19LoggedFingerprint.fingerprint (d n) b := rfl

end
end OwfCommit.V19HeavyCyclicOperations

