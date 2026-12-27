import OwfCommit.Circuits.ControllerBounds.Padding
import OwfCommit.Recording.HeavySources.PrefixWorkspace
import OwfCommit.Recording.HeavySources.RetainedTrial
import OwfCommit.Recording.HeavySources.WorkspaceSender

/-! One finite memory layout for the sender across all protected source
copies and controls. Give the recorder total operations even on unreachable
prefixes or when the sender aborts before the first protected copy. -/
namespace OwfCommit.HeavySharedRecorder

open ClassicalInteraction NativeSenderOpening ProverInstruments RecorderInstrument PublicHashKey
open SourceStopExecution PrivateStopping HeavyCommonWorkspace HeavyPrefixWorkspace
open RetainedWorkspace
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 1800

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]

abbrev Context := Option (Σ i : Copy I f n, ↥(ControllerBoundPadding.source n (tree C (A I f) n (ExchangeGrammar.rule I.wire f) (FreshParent.sourceCut I.wire f n normal i))))

def family : Context I f C n normal → Instrument (HeavyFreshTrial.Opened I f n) C.memory
  | none => TrialDilation.halt none C.memory
  | some ⟨i,q⟩ => HeavyPreparation.instrument I f C n normal factory positive L negate blank W i q.val.1 q.val.2

local notation "F₀" => family I f C n normal factory positive L negate blank W

def select (i : Copy I f n) (t : Transcript) (ctrl : C.Control) : Context I f C n normal :=
  if h : (t,ctrl) ∈ ControllerBoundPadding.source n (tree C (A I f) n (ExchangeGrammar.rule I.wire f) (FreshParent.sourceCut I.wire f n normal i))
  then some ⟨i,⟨(t,ctrl),h⟩⟩ else none

def instrument (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :=
  atPrefix F₀ (select I f C n normal i t ctrl)

local notation "J₀" => instrument I f C n normal factory positive L negate blank W

theorem width (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :
    InstrumentDilation.workspace (J₀ i t ctrl) = 1 + ∑ x, common F₀ x :=
  common_dimension ..

theorem blank_eq (i j : Copy I f n) (t u : Transcript) (c k : C.Control) :
    InstrumentDilation.blank (J₀ i t c) = InstrumentDilation.blank (J₀ j u k) := by
  apply common_blank

theorem supported_law (i : Copy I f n) (t : Transcript) (c : C.Control)
    (reached : (t,c) ∈ tree C (A I f) n (ExchangeGrammar.rule I.wire f) (FreshParent.sourceCut I.wire f n normal i))
    (ρ : State C.memory) :
    Quantum.law (J₀ i t c) ρ =
      Quantum.law (HeavyPreparation.instrument I f C n normal factory positive L negate blank W i t c) ρ := by
  unfold instrument
  rw [atPrefix_law]
  simp only [select,dite_eq_left (ControllerBoundPadding.mem_source (n := n) reached),family]

/-- Use a single lifted sender for all copies, without choosing a reachable
prefix. Every lookup acts on its actual memory dimension. -/
def circuit (slots ref : ℕ) (reference : Fin ref) : Circuit :=
  HeavyWorkspaceSender.retainedCircuit C (atPrefix F₀ none) slots ref reference

theorem circuit_memory (slots ref : ℕ) (reference : Fin ref) (i : Copy I f n) (t : Transcript) (ctrl : C.Control) :
    (circuit I f C n normal factory positive L negate blank W slots ref reference).memory =
      dim (J₀ i t ctrl) slots ref := rfl

end
end OwfCommit.HeavySharedRecorder
