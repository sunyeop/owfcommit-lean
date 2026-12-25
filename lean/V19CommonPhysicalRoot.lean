import V19FiniteProofPadding
import V19HeavyPhysicalRoot
import V19HeavyCommonWorkspace
import V19HeavyNativeReadout
import V19HeavyReflectedMarginal
import V19RootCoverage

/-! All native root contexts use the same finite bank. Padding equalizes
the dilation's outcome ranks and leaves each context's instrument law
unchanged on the sender. -/
namespace OwfCommit.V19CommonPhysicalRoot

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument
open SourceRootReadout SourceStopExecution V19RetainedWorkspace V19HeavyHistoryWorkspace
open V19HeavyCommonWorkspace V19HeavyRetainedRead
open scoped Classical ENNReal
noncomputable section

section Common

variable {P A : Type} [Fintype P] [Fintype A] {d : ℕ}
  (family : P → Instrument (Option A) d) (anchor : P) (slots ref : ℕ)

private abbrev padded := atPrefix family

/-- A single type for the retained bank, whichever public root is active. -/
abbrev Bank := dim (padded family anchor) slots ref

abbrev Working := d * InstrumentDilation.workspace (padded family anchor)

/-- The standard initialized state on the shared bank. -/
def init (reference : Fin ref) (ρ : State d) : State (Bank family anchor slots ref) :=
  (initialized (padded family anchor) slots ref reference ρ).state

theorem initialized_window (reference : Fin ref) (ρ : State d) :
    V19HeavyPhysicalRoot.Window (padded family anchor) slots ref 0 (init family anchor slots ref reference ρ).density :=
  V19HeavyPhysicalRoot.initialized_window (padded family anchor) slots ref reference ρ

/-- Common padding fixes the physical coordinates and the blank predicate. -/
theorem blank_iff (p : P) (j : Fin slots) (ρ : Operator (Bank family anchor slots ref)) :
    BlankAt (padded family p) slots ref j ρ ↔ BlankAt (padded family anchor) slots ref j ρ := Iff.rfl

theorem sender_eq (p : P) (j : Fin slots) (ρ : State (Bank family anchor slots ref)) :
    sender (padded family p) slots ref j ρ = sender (padded family anchor) slots ref j ρ := rfl

variable [NeZero slots] {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : Instrument Ω d) (estimate : Ω → Instrument E d)
  (repair : Ω → E → Operator (Bank family anchor slots ref) → Instrument Unit (Working family anchor))

/-- Install the context's physical gate and decoder on the same bank. -/
def plan (p : P) : Plan Ω E A (Bank family anchor slots ref) :=
  V19HeavyPhysicalRoot.plan (padded family p) slots ref prepare estimate repair

/-- A blank trial on the common bank reads the unpadded instrument for the
selected context, including its native failure outcome. -/
theorem trial_law (p : P) (ω : Ω) (ρ : State (Bank family anchor slots ref))
    (ready : BlankAt (padded family anchor) slots ref 0 ρ.density) :
    Quantum.law ((plan family anchor slots ref prepare estimate repair p).trial ω) ρ =
      Quantum.law (family p) (sender (padded family anchor) slots ref 0 ρ) :=
  (V19HeavyPhysicalRoot.trial_law (padded family p) slots ref prepare estimate repair ω ρ ready).trans
    (atPrefix_law family p (sender (padded family anchor) slots ref 0 ρ))

open private OwfCommit.V19HeavyPhysicalRoot.posterior_window OwfCommit.V19HeavyPhysicalRoot.plan_window_steps
  from V19HeavyPhysicalRoot

/-- Each completed cycle consumes one slot. The remaining blank window is
available on the same physical state to a later root context. -/
theorem stopped_window (p : P) (T : ℕ) [NeZero T] (used : ℕ) (ρ : State (Bank family anchor slots ref))
    {z : StoppedOutcome Ω E A T} {σ : State (Bank family anchor slots ref)}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((plan family anchor slots ref prepare estimate repair p).liveStopped T) ρ).support)
    (ready : V19HeavyPhysicalRoot.Window (padded family anchor) slots ref used ρ.density) :
    V19HeavyPhysicalRoot.Window (padded family anchor) slots ref (used+z.2.1.val) σ.density :=
  OwfCommit.V19HeavyPhysicalRoot.posterior_window (padded family p) slots ref _
    (OwfCommit.V19HeavyPhysicalRoot.plan_window_steps (padded family p) slots ref prepare estimate repair)
    T used ρ seen ready

/-- A real supported stop yields the same fresh word law on the retained
posterior. This compares the laws without modifying the stopped state. -/
theorem stopped_law (p : P) (T : ℕ) [NeZero T] (used : ℕ) (fits : used+T ≤ slots)
    (ρ : State (Bank family anchor slots ref)) {z : StoppedOutcome Ω E A T} {σ : State (Bank family anchor slots ref)}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((plan family anchor slots ref prepare estimate repair p).liveStopped T) ρ).support)
    (ready : V19HeavyPhysicalRoot.Window (padded family anchor) slots ref used ρ.density) :
    Quantum.law ((plan family anchor slots ref prepare estimate repair p).trial z.1) σ =
      Quantum.law (family p) (sender (padded family anchor) slots ref 0 σ) :=
  trial_law family anchor slots ref prepare estimate repair p z.1 σ
    (V19HeavyPhysicalRoot.liveStopped_blank (padded family p) slots ref prepare estimate repair T used fits ρ seen ready)

end Common

section Programs

variable {P A Ω E : Type} [Fintype P] [Fintype A] [Fintype Ω] [Fintype E] {d : ℕ}
  (family : P → Instrument (Option A) d) (anchor : P) (slots ref : ℕ) [NeZero slots]
  (prepare : P → Instrument Ω d) (estimate : P → Ω → Instrument E d)
  (repair : P → Ω → E → Operator (Bank family anchor slots ref) → Instrument Unit (Working family anchor))
  (guess : P → Ω → Instrument Bool d)

/-- All contexts satisfy the global physical cycle and trial identities on
one common register and with arbitrary reference operators. -/
def program : RecorderRepairCost.Program
    (fun p => plan family anchor slots ref (prepare p) (estimate p) (repair p) p) where
  gate p := (V19HeavyPhysicalRoot.program (padded family p) slots ref (prepare p) (estimate p) (repair p) (guess p)).gate ()
  read p := (V19HeavyPhysicalRoot.program (padded family p) slots ref (prepare p) (estimate p) (repair p) (guess p)).read ()
  fix p := (V19HeavyPhysicalRoot.program (padded family p) slots ref (prepare p) (estimate p) (repair p) (guess p)).fix ()
  guess p := (V19HeavyPhysicalRoot.program (padded family p) slots ref (prepare p) (estimate p) (repair p) (guess p)).guess ()
  cycle p := (V19HeavyPhysicalRoot.program (padded family p) slots ref (prepare p) (estimate p) (repair p) (guess p)).cycle ()
  trialTrace p :=
    (V19HeavyPhysicalRoot.program (padded family p) slots ref (prepare p) (estimate p) (repair p) (guess p)).trialTrace ()

private theorem bind_congr_onSupport {X Y : Type} (μ : PMF X) {f g : X → PMF Y}
    (same : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  rw [← PMF.bindOnSupport_eq_bind μ f, ← PMF.bindOnSupport_eq_bind μ g]
  exact congrArg (PMF.bindOnSupport μ) (funext fun x => funext (same x))

local notation "P₀" => (fun p => plan family anchor slots ref (prepare p) (estimate p) (repair p) p)

/-- Context selection can use any joint law with the incoming state. The
native comparison retains the selected context, complete stop record, and
full physical posterior with their original weights. -/
theorem mixed_stopped_law (T : ℕ) [NeZero T] (used : ℕ) (fits : used+T ≤ slots)
    (μ : PMF (P × State (Bank family anchor slots ref)))
    (ready : ∀ x ∈ μ.support,
      V19HeavyPhysicalRoot.Window (padded family anchor) slots ref used x.2.density) :
    (μ.bind fun x => (V19RecorderInstrument.measured (((P₀) x.1).liveStopped T) x.2).bind fun z =>
      (Quantum.law (((P₀) x.1).trial z.1.1) z.2).map (fun word => (x.1,z.1,z.2,word))) =
    (μ.bind fun x => (V19RecorderInstrument.measured (((P₀) x.1).liveStopped T) x.2).bind fun z =>
      (Quantum.law (family x.1) (sender (padded family anchor) slots ref 0 z.2)).map
        (fun word => (x.1,z.1,z.2,word))) := by
  apply bind_congr_onSupport μ
  intro x hx
  apply bind_congr_onSupport
  intro z seen
  rw [stopped_law family anchor slots ref (prepare x.1) (estimate x.1) (repair x.1)
    x.1 T used fits x.2 seen (ready x hx)]

end Programs

section OuterBank

open V19HeavyWorkspaceSender

variable {X Ω E Y : Type} [Fintype X] [Fintype Ω] [Fintype E] [Fintype Y] {d : ℕ}
  (J : Instrument X d) (slots ref : ℕ) (P : Plan Ω E Y d)

/-- Adding an outer spectator bank to a physical root preserves the joint
stop record and reduced posterior. This applies to the extra source bank. -/
theorem lifted_stop_map (T : ℕ) [NeZero T] (ρ : State (dim J slots ref)) :
    (V19RecorderInstrument.measured ((V19HeavyReachableWindow.liftPlan J slots ref P).liveStopped T) ρ).map
      (fun z => (z.1,(retainedLayout J slots ref).reducedState z.2)) =
    V19RecorderInstrument.measured (P.liveStopped T) ((retainedLayout J slots ref).reducedState ρ) := by
  rw [V19HeavyNativeReadout.root_measured_eq]
  exact V19HeavyWorkspaceContinuation.measured_lift _ _ _

end OuterBank

section PublicTree

open V19HeavyWorkspaceSender V19HeavyPrefixWorkspace V19KeyInjection

variable (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
  (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)

set_option backward.isDefEq.respectTransparency false in
private theorem successors_lift (tape : Tape A n) (j : ℕ) (p : Coordinate C) :
    successors (circuit C memory opening blank) A n R tape j p = successors C A n R tape j p := by
  unfold successors
  ext q
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
  apply exists_congr
  intro o
  have hr : ((circuit C memory opening blank).send j p.1 p.2).report o = (C.send j p.1 p.2).report o := rfl
  rw [hr]
  cases (C.send j p.1 p.2).report o <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fixed_tree_lift (tape : Tape A n) (j : ℕ) :
    fixed (circuit C memory opening blank) A n R tape j = fixed C A n R tape j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext q
    simp only [fixed,ih,Finset.mem_biUnion,successors_lift C memory opening blank]
    constructor <;> rintro ⟨p,hp,hq⟩ <;> exact ⟨p,hp,hq⟩

set_option backward.isDefEq.respectTransparency false in
/-- The finite public-prefix tree can be constructed before allocating
the bank. Lifting the sender preserves its finite reports and controls. -/
theorem tree_lift (j : ℕ) :
    tree (circuit C memory opening blank) A n R j = tree C A n R j := by
  unfold tree
  ext q
  simp only [Finset.mem_biUnion,fixed_tree_lift C memory opening blank]

end PublicTree

section NativeContexts

open V19PrivateStopping V19PublicKey V19KeyInjection V19HeavyPrefixWorkspace TwoPhaseCommitment
open private OwfCommit.V19RootCoverage.cut from V19RootCoverage

abbrev MaskCoordinate (C : Circuit) := Transcript × Message × C.Control

def masks (C : Circuit) (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule) (j : ℕ) : Finset (MaskCoordinate C) :=
  (tree C A n R j).biUnion fun p =>
    Finset.univ.biUnion fun o : Fin (C.send j p.1 p.2).outcomes =>
      match (C.send j p.1 p.2).report o with
      | none => ∅
      | some (m,c) => {(p.1,m,c)}

set_option backward.isDefEq.respectTransparency false in
theorem masks_lift (C : Circuit) {w : ℕ} (memory : V19HeavyWorkspaceSender.Layout C.memory w)
    (opening : V19HeavyWorkspaceSender.Layout C.output w) (blank : Fin w)
    (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule) (j : ℕ) :
    masks (V19HeavyWorkspaceSender.circuit C memory opening blank) A n R j = masks C A n R j := by
  unfold masks
  ext q
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,tree_lift C memory opening blank]
  apply exists_congr
  intro p
  apply and_congr_right
  intro _
  apply exists_congr
  intro o
  have hr : ((V19HeavyWorkspaceSender.circuit C memory opening blank).send j p.1 p.2).report o =
      (C.send j p.1 p.2).report o := rfl
  rw [hr]
  cases (C.send j p.1 p.2).report o <;> rfl

theorem sendMask_mem {C : Circuit} {M : Type} (A : TwoPhaseCommitment.Schedule) (n : ℕ) (R : PublicStop.Rule)
    (j : ℕ) (t : Transcript) (ctrl : C.Control) (s : State C.memory) (mem : M)
    (ready : (t,ctrl) ∈ tree C A n R j) {m : V19PostMaskCut.Masked C M}
    (seen : some m ∈ (V19PostMaskCut.sendMask j t (ctrl,s) mem).support) :
    (m.transcript,m.packet,m.control) ∈ masks C A n R j := by
  rw [V19PostMaskCut.sendMask, Action.run, PMF.map_comp] at seen
  obtain ⟨o,_,h⟩ := (PMF.mem_support_map_iff _ _ _).mp seen
  change (Function.comp _ _) o = some m at h
  rcases hr : (C.send j t ctrl).report o with _ | ⟨packet,next⟩
  · simp [hr] at h
  · simp only [Function.comp_apply, hr, Option.map_some] at h
    cases Option.some.inj h
    apply Finset.mem_biUnion.mpr
    refine ⟨(t,ctrl),ready,?_⟩
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ o, by simp [hr]⟩

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev R := V19Abort.rule I.wire f
abbrev Copy := Fin ((A I f).copies.count n)
private abbrev cut (i : Copy I f n) := OwfCommit.V19RootCoverage.cut I f n i
abbrev Context := (i : Copy I f n) × ↥(V19FiniteProofPadding.mask n (masks C (A I f) n (R I f) (cut I f n i)))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1800 in
theorem preRoot_mem (normal : (A I f).normal n = true)
    {W T sites padded estimates seeds indices fingerprints : ℕ} {Image Ω E : Type}
    [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin padded)] [NeZero W] [Fintype Ω] [Fintype E]
    (ops : Copy I f n → Transcript → C.Control →
      SourceStopExecution.Recorder.Operations sites padded C.memory estimates seeds indices fingerprints Image)
    (initial : Copy I f n → V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites)
    (root : Copy I f n → Transcript → Message → C.Control →
      V19SourceInstrument.Saved T padded estimates seeds indices fingerprints sites → Plan Ω E (Bits (F.width n)) C.memory)
    (comp : Fin ((A I f).componentsPred n + 1)) (i : Copy I f n)
    {m} (seen : some m ∈ (V19RootCoverage.preRootLaw I f C n normal ops initial root comp i (W := W)).support) :
    (m.transcript,m.packet,m.control) ∈ masks C (A I f) n (R I f) (cut I f n i) := by
  unfold V19RootCoverage.preRootLaw at seen
  obtain ⟨past,_,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp seen
  obtain ⟨p,hp,after⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
  rcases p with _ | p
  · simp [V19RootCoverage.sendAtMask] at after
  · have context := pruned_mem _ _ _ _ _ _ _ _ hp
    exact sendMask_mem (A I f) n (R I f) (OwfCommit.V19RootCoverage.cut I f n i)
      p.transcript p.control p.state p.memory context after


end NativeContexts

section NativeFactory

open V19PublicKey V19HeavyWorkspaceSender V19HeavyWorkspaceReflection

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (A I f).normal n = true)
  (L : V19InstrumentReflection.Implementation C) (sign : Bool) (positive : 1 ≤ n)

/-- The finite family consists of the original native instruments after
each allowed mask. The default context has the ordinary failure label. -/
def nativeFamily : Option (Context I f C n) → Instrument (Option (Bits (F.width n))) C.memory
  | none => V19TrialDilation.halt none C.memory
  | some ⟨i,q⟩ => V19PrivateRootTrial.instrument I f C (R I f) n i normal L sign positive
      q.val.1 q.val.2.1 q.val.2.2

def select (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) : Option (Context I f C n) :=
  if h : (t,mask,ctrl) ∈ V19FiniteProofPadding.mask n (masks C (A I f) n (R I f) (cut I f n i))
  then some ⟨i,⟨(t,mask,ctrl),h⟩⟩ else none

local notation "N₀" => (nativeFamily I f C n normal L sign positive)
local notation "J₀" => (atPrefix N₀ none)

theorem selected_native (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (reached : (t,mask,ctrl) ∈ masks C (A I f) n (R I f) (cut I f n i)) :
    N₀ (select I f C n i t mask ctrl) =
      V19PrivateRootTrial.instrument I f C (R I f) n i normal L sign positive t mask ctrl := by
  simp only [select,dite_eq_left (V19FiniteProofPadding.mem_mask (n := n) reached),nativeFamily]

variable (slots ref : ℕ) [NeZero slots] (reference : Fin ref)

local notation "memory" => (retainedLayout J₀ slots ref)
local notation "opening" => (Layout.product C.output (retainedCount J₀ slots ref))
local notation "blank" => (retainedBlank J₀ slots ref reference)

/-- One widened sender circuit for every copy, transcript, mask and
control. No context chooses the dimension of this circuit. -/
abbrev physicalCircuit : Circuit := retainedCircuit C J₀ slots ref reference

local notation "C₊" => (physicalCircuit I f C n normal L sign positive slots ref reference)
local notation "L₊" => (implementation C memory opening blank L)
local notation "bank" => (Bank N₀ none slots ref)

variable {Ω E : Type} [Fintype Ω] [Fintype E]
  (prepare : Copy I f n → Transcript → Message → C.Control → Instrument Ω C.memory)
  (estimate : Copy I f n → Transcript → Message → C.Control → Ω → Instrument E C.memory)

local notation "Rep" => (Copy I f n → Transcript → Message → C.Control → Ω → E → Operator bank →
  Instrument Unit (Working N₀ none))

set_option maxHeartbeats 800000 in
/-- Use the observed public mask to dispatch the root operation on the
common physical bank. -/
def factory (repair : Rep) (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control) :
    Plan Ω E (Bits (F.width n)) bank :=
  plan N₀ none slots ref (prepare i t mask ctrl) (estimate i t mask ctrl) (repair i t mask ctrl)
    (select I f C n i t mask ctrl)

local notation "Root" => (factory I f C n normal L sign positive slots ref prepare estimate)

set_option maxHeartbeats 1500000 in
/-- On the actual stopped posterior of a supported context, the trial of
the physical root factory reads the native word of the same widened sender. -/
theorem factory_stopped_native_law (repair : Rep)
    (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (reached : (t,mask,ctrl) ∈ masks C (A I f) n (R I f) (cut I f n i))
    (T : ℕ) [NeZero T] (used : ℕ) (fits : used+T ≤ slots) (ρ : State bank)
    {z : StoppedOutcome Ω E (Bits (F.width n)) T} {σ : State bank}
    (seen : (z,σ) ∈ (V19RecorderInstrument.measured ((Root repair i t mask ctrl).liveStopped T) ρ).support)
    (ready : V19HeavyPhysicalRoot.Window J₀ slots ref used ρ.density) :
    Quantum.law ((Root repair i t mask ctrl).trial z.1) σ =
      Quantum.law (V19PrivateRootTrial.instrument I f C₊ (R I f) n i normal L₊ sign positive t mask ctrl) σ := by
  let p := select I f C n i t mask ctrl
  have raw := stopped_law N₀ none slots ref (prepare i t mask ctrl) (estimate i t mask ctrl) (repair i t mask ctrl)
    p T used fits ρ seen ready
  have nativeEq := selected_native I f C n normal L sign positive i t mask ctrl reached
  have senderEq := V19HeavyWorkspaceContinuation.retained_sender J₀ slots ref 0 σ
  have lifted := V19HeavyReflectedMarginal.rootWord_law I f C memory opening blank (R I f) n i L sign positive normal t mask ctrl σ
  exact raw.trans ((congrArg (fun J => Quantum.law J (sender J₀ slots ref 0 σ)) nativeEq).trans
    ((congrArg (Quantum.law (V19PrivateRootTrial.instrument I f C (R I f) n i normal L sign positive t mask ctrl))
      senderEq.symm).trans lifted.symm))

/-- The root callback has the recorder's saved-record argument. Its gate
and choice of mode only use the already observed public context. -/
def rootFactory {Saved : Type} (repair : Rep) (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (_ : Saved) : Plan Ω E (Bits (F.width n)) bank := Root repair i t mask ctrl

section Reached

variable {W T sites count estimates seeds indices fingerprints : ℕ} {Image : Type}
  [Nonempty (Fin seeds)] [Nonempty (Fin T)] [Nonempty (Fin count)] [NeZero W]

local notation "SourceLog" => (V19SourceInstrument.Saved T count estimates seeds indices fingerprints sites)
local notation "Root₊" => (rootFactory I f C n normal L sign positive slots ref prepare estimate (Saved := SourceLog))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1800 in
/-- The native comparator required by `captureRoot_replay_onSupport` on
an actual reached mask of this root factory. The incoming bank's blank
window is the quantum input invariant needed by the physical construction. -/
theorem preRoot_stopped_native_law (repair : Rep)
    (ops : Copy I f n → Transcript → C.Control →
      SourceStopExecution.Recorder.Operations sites count bank estimates seeds indices fingerprints Image)
    (initial : Copy I f n → SourceLog) (comp : Fin ((A I f).componentsPred n+1)) (i : Copy I f n)
    {m} (seen : some m ∈ (V19RootCoverage.preRootLaw I f C₊ n normal ops initial (Root₊ repair) comp i (W := W)).support)
    (used : ℕ) (fits : used+W ≤ slots) (ready : V19HeavyPhysicalRoot.Window J₀ slots ref used m.state.density) :
    ∀ z ∈ (V19RootCoverage.stoppedRoot I f C₊ n (Root₊ repair) i m (W := W)).support,
      Quantum.law ((Root₊ repair i m.transcript m.packet m.control (m.memory.sources i)).trial z.1.1) z.2 =
        Quantum.law (V19PrivateRootTrial.instrument I f C₊ (R I f) n i normal L₊ sign positive
          m.transcript m.packet m.control) z.2 := by
  intro z stopped
  have actual := preRoot_mem I f C₊ n normal ops initial (Root₊ repair) comp i seen
  have eq := masks_lift C memory opening blank (A I f) n (R I f) (cut I f n i)
  have reached : (m.transcript,m.packet,m.control) ∈ masks C (A I f) n (R I f) (cut I f n i) :=
    eq ▸ actual
  exact factory_stopped_native_law I f C n normal L sign positive slots ref reference prepare estimate repair
    i m.transcript m.packet m.control reached W used fits m.state stopped ready

end Reached

end NativeFactory

end
end OwfCommit.V19CommonPhysicalRoot
