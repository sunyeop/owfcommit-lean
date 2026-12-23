import V19CommonRootReachBanks
import V19CommonRootReachInduct

/-! The actual pre-root execution with a physical root bank inside the
sender and a separate outer source bank. -/
namespace OwfCommit.V19CommonRootReach

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument SourceRootReadout
open SourceStopExecution V19PublicKey V19PrivateStopping V19RetainedWorkspace V19HeavyWorkspaceSender
open V19CommonRootReachSource V19CommonRootReachBanks V19CommonRootReachInduct
open scoped Classical ENNReal
noncomputable section

open private OwfCommit.V19RootCoverage.cut from V19RootCoverage

section Nested

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true)
  {X Y : Type} [Fintype X] [Fintype Y]
  (J : Instrument X C.memory) (rootSlots rootRef : ℕ) (rootReference : Fin rootRef)
  (S : Instrument Y (dim J rootSlots rootRef)) (sourceSlots sourceRef : ℕ) (sourceReference : Fin sourceRef)

private abbrev grid := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((grid I f).copies.count n)
local notation "innerCircuit" => (retainedCircuit C J rootSlots rootRef rootReference)
local notation "outerCircuit" => (retainedCircuit innerCircuit S sourceSlots sourceRef sourceReference)
local notation "outer" => (retainedLayout S sourceSlots sourceRef)

/-- Only the unused inner root slots are constrained. The outer source
slots remain part of the same physical posterior. -/
def Window (used : ℕ) (ρ : State (outer).dim) : Prop :=
  V19HeavyPhysicalRoot.Window J rootSlots rootRef used ((outer).reducedState ρ).density

local notation "readyAt" => (Window C J rootSlots rootRef S sourceSlots sourceRef)

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image Ω E : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W] [Fintype Ω] [Fintype E]

local notation "SourceLog" => (V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites)

variable (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded (dim S sourceSlots sourceRef) estimates seeds indices fingerprints Image)
  (initial : Copy I f n → V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites)
  (root : Copy I f n → Transcript → Message → C.Control →
    V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites →
    Plan Ω E (Bits (F.width n)) (dim J rootSlots rootRef))
  (component : Fin ((grid I f).componentsPred n+1))

set_option maxHeartbeats 800000 in
private def outerRoot (i : Copy I f n) (t : Transcript) (mask : Message)
    (ctrl : (outerCircuit).Control) (log : SourceLog) : Plan Ω E (Bits (F.width n)) (outerCircuit).memory :=
  V19HeavyReachableWindow.liftPlan S sourceSlots sourceRef (root i t mask (show C.Control from ctrl) log)

local notation "root₊" => (outerRoot I f C n J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference
  (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
  (indices := indices) (fingerprints := fingerprints) (Ω := Ω) (E := E) root)
local notation "active" => (componentActive (grid I f) n component)
local notation "MaskRow" => (V19PostMaskCut.Masked outerCircuit
  (V19OrderedRecorder.Memory F (grid I f) n W SourceLog))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private def reachedLaw (i : Copy I f n) :=
  @V19RootCoverage.preRootLaw d F I f outerCircuit n normal W T sites padded estimates seeds indices fingerprints Image
    ‹Nonempty (Fin seeds)› ‹Nonempty (Fin T)› ‹Nonempty (Fin padded)› ‹NeZero W› Ω E ‹Fintype Ω› ‹Fintype E›
    ops initial root₊ component i

local notation "arrivals" => (reachedLaw I f C n normal J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference
  (W := W) (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
  (indices := indices) (fingerprints := fingerprints) (Image := Image) (Ω := Ω) (E := E) ops initial root component)

/-- Locality of each actual source operation at each inner root slot. -/
def SourceLocal : Prop := ∀ (i : Copy I f n) t ctrl j,
  Local (innerSector J rootSlots rootRef S sourceSlots sourceRef j) (ops i t ctrl)

local notation "InnerLocal" => (SourceLocal I f C n J rootSlots rootRef S sourceSlots sourceRef ops)

private theorem window_equiv (used : ℕ) (ρ : State (outerCircuit).memory) :
    readyAt used ρ ↔ SectorWindow outerCircuit (innerSector J rootSlots rootRef S sourceSlots sourceRef) used ρ := by
  constructor
  · intro ready j fit
    exact (blank_reduce_iff J rootSlots rootRef S sourceSlots sourceRef j ρ).mp (ready j fit)
  · intro ready j fit
    exact (blank_reduce_iff J rootSlots rootRef S sourceSlots sourceRef j ρ).mpr (ready j fit)

private theorem send_window (j : ℕ) (t : Transcript) (c : C.Control) (used : ℕ)
    (ρ : State (outerCircuit).memory) (ready : readyAt used ρ) (msg : Message) (ctrl : C.Control) (σ : State (outerCircuit).memory)
    (seen : some (msg,ctrl,σ) ∈ (((outerCircuit).send j t c).run ρ).support) : readyAt used σ :=
  action_window J rootSlots rootRef S sourceSlots sourceRef (C.send j t c) used ρ seen ready

private theorem initial_window : readyAt 0 (outerCircuit).initial := by
  have source := retainedCircuit_initial innerCircuit S sourceSlots sourceRef sourceReference
  have inner := retained_initial S sourceSlots sourceRef sourceReference (innerCircuit).initial
  have rootState := retainedCircuit_initial C J rootSlots rootRef rootReference
  have initial := (congrArg (outer).reducedState source).trans (inner.trans rootState)
  exact (congrArg (fun ρ : State (dim J rootSlots rootRef) =>
    V19HeavyPhysicalRoot.Window J rootSlots rootRef 0 ρ.density) initial).mpr
      (V19HeavyPhysicalRoot.initialized_window J rootSlots rootRef rootReference C.initial)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first enabled root is reached with its entire inner bank blank. -/
theorem first_preRoot_window (locality : InnerLocal) (i : Copy I f n)
    (first : ∀ k : Copy I f n, k.val < i.val → active k = false) {m : MaskRow}
    (seen : some m ∈ ((arrivals) i).support) :
    readyAt 0 m.state := by
  unfold reachedLaw at seen
  let window := window_equiv C J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference
  apply (window 0 m.state).mpr
  refine first_preRoot_sector I f outerCircuit n normal (W := W) (Ω := Ω) (E := E) ops initial root₊ component
    (innerSector J rootSlots rootRef S sourceSlots sourceRef) locality ?_ ?_ i first seen
  · exact (window 0 (outerCircuit).initial).mp
      (initial_window C J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference)
  · intro j t c ρ ready msg ctrl σ seen
    apply (window 0 σ).mp
    exact send_window C J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference j t c 0 ρ
      ((window 0 ρ).mpr ready) msg ctrl σ seen

set_option maxHeartbeats 1700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Propagate the nested blank window to the actual mask. The source-side
condition concerns single physical branch matrices. Earlier roots consume
their recorded stops and are charged at most `W-1` each. -/
theorem preRoot_window (locality : InnerLocal)
    (rootStep : ∀ i t mask ctrl log used (ρ : State (innerCircuit).memory),
      V19HeavyPhysicalRoot.Window J rootSlots rootRef used ρ.density →
      ∀ (z : StoppedOutcome Ω E (Bits (F.width n)) W) σ,
        (z,σ) ∈ (V19RecorderInstrument.measured ((root i t mask ctrl log).liveStopped W) ρ).support →
        V19HeavyPhysicalRoot.Window J rootSlots rootRef (used+z.2.1.val) σ.density)
    (i : Copy I f n) {m : MaskRow}
    (seen : some m ∈ ((arrivals) i).support) :
    readyAt (usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i)) m.state := by
  unfold reachedLaw at seen
  let window := window_equiv C J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference
  apply (window _ m.state).mpr
  refine preRoot_sector I f outerCircuit n normal (W := W) (Ω := Ω) (E := E) ops initial root₊ component
    (innerSector J rootSlots rootRef S sourceSlots sourceRef) locality ?_ ?_ ?_ i seen
  · exact (window 0 (outerCircuit).initial).mp
      (initial_window C J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference)
  · intro j t c u ρ ready msg ctrl σ seen
    apply (window u σ).mp
    exact send_window C J rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference j t c u ρ
      ((window u ρ).mpr ready) msg ctrl σ seen
  · intro i t mask ctrl log u ρ ready z σ stop
    apply (window (u+z.2.1.val) σ).mp
    exact rootStep i t mask ctrl log u ((outer).reducedState ρ) ((window u ρ).mpr ready) z ((outer).reducedState σ)
      (lifted_stop_support S sourceSlots sourceRef (root i t mask ctrl log) W ρ stop)

end Nested

section Common

set_option maxHeartbeats 1000000
set_option maxRecDepth 1600

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (grid I f).normal n = true)
  {P Y Ω E : Type} [Fintype P] [Fintype Y] [Fintype Ω] [Fintype E]
  (family : P → Instrument (Option (Bits (F.width n))) C.memory) (anchor : P)
  (rootSlots rootRef : ℕ) [NeZero rootSlots] (rootReference : Fin rootRef)

local notation "J₀" => (V19HeavyCommonWorkspace.atPrefix family anchor)
local notation "innerCircuit" => (retainedCircuit C J₀ rootSlots rootRef rootReference)

variable (S : Instrument Y (dim (V19HeavyCommonWorkspace.atPrefix family anchor) rootSlots rootRef)) (sourceSlots sourceRef : ℕ)
  (sourceReference : Fin sourceRef)

local notation "outerCircuit" => (retainedCircuit innerCircuit S sourceSlots sourceRef sourceReference)

variable {W T sites padded estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W]

local notation "SourceLog" => (V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites)

variable (chooseContext : Copy I f n → Transcript → Message → C.Control → P)
  (prepare : P → Instrument Ω C.memory) (estimate : P → Ω → Instrument E C.memory)
  (repair : P → Ω → E → Operator (dim (V19HeavyCommonWorkspace.atPrefix family anchor) rootSlots rootRef) →
    Instrument Unit (C.memory * InstrumentDilation.workspace (V19HeavyCommonWorkspace.atPrefix family anchor)))
  (ops : Copy I f n → Transcript → C.Control →
    SourceStopExecution.Recorder.Operations sites padded (dim S sourceSlots sourceRef) estimates seeds indices fingerprints Image)
  (initial : Copy I f n → V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites)
  (component : Fin ((grid I f).componentsPred n+1))

local notation "innerPlan" => (fun p => V19CommonPhysicalRoot.plan family anchor rootSlots rootRef
  (prepare p) (estimate p) (repair p) p)
local notation "root" => (fun i t mask ctrl (_ : SourceLog) => (innerPlan) (chooseContext i t mask ctrl))
local notation "arrivals" => (reachedLaw I f C n normal J₀ rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference
  (W := W) (T := T) (sites := sites) (padded := padded) (estimates := estimates) (seeds := seeds)
  (indices := indices) (fingerprints := fingerprints) (Image := Image) (Ω := Ω) (E := E) ops initial root component)
local notation "MaskRow" => (V19PostMaskCut.Masked outerCircuit
  (V19OrderedRecorder.Memory F (grid I f) n W SourceLog))

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 1800 in
set_option backward.isDefEq.respectTransparency false in
/-- The prior roots are the common-bank physical plans. Their supported
stops supply the exact budget transition, leaving only the local source
matrix condition at the public pre-root law. -/
theorem common_preRoot_window
    (sourceLocal : SourceLocal I f C n J₀ rootSlots rootRef S sourceSlots sourceRef ops)
    (i : Copy I f n) {m : MaskRow}
    (seen : some m ∈ ((arrivals) i).support) :
    Window C J₀ rootSlots rootRef S sourceSlots sourceRef
      (usedBefore (rootCost I f n component W) (OwfCommit.V19RootCoverage.cut I f n i)) m.state := by
  refine preRoot_window I f C n normal J₀ rootSlots rootRef rootReference S sourceSlots sourceRef sourceReference
    (W := W) ops initial root component sourceLocal ?_ i seen
  intro k t mask ctrl _ u ρ ready z σ stop
  let p := chooseContext k t mask ctrl
  exact V19CommonPhysicalRoot.stopped_window family anchor rootSlots rootRef
    (prepare p) (estimate p) (repair p) p W u ρ stop ready

end Common

end
end OwfCommit.V19CommonRootReach
