import V19HeavyBankSize
import V19HeavyReachedReadout
import V19HeavyReflectedMarginal

/-! The concrete retained sender has the physical source readout of its
own native reflected continuation. The root lift is compared on full
conditional states before tracing out the source bank. -/
namespace OwfCommit.V19HeavyNativeReadout

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments SourceRootReadout
open SourceStopExecution SourceStopExecution.Recorder RecorderInstrument V19PrivateStopping
open V19HeavyWorkspaceSender V19HeavyReachableWindow V19RetainedWorkspace
open scoped Classical ENNReal Kronecker
noncomputable section
set_option maxRecDepth 1900

section Joint

variable {d w : ℕ} (memory : Layout d w)

private def flatten (ρ : JointOperator d w) : Operator memory.dim :=
  ρ.submatrix memory.coordinates memory.coordinates

private def unflatten (ρ : Operator memory.dim) : JointOperator d w :=
  ρ.submatrix memory.coordinates.symm memory.coordinates.symm

private theorem flat_inverse (ρ : Operator memory.dim) : flatten memory (unflatten memory ρ) = ρ := by
  ext a b : 1
  simp [flatten,unflatten]

private theorem flat_smul (a : ℝ) (ρ : JointOperator d w) :
    flatten memory (a • ρ) = a • flatten memory ρ := rfl

private theorem flat_branch {Y : Type} [Fintype Y] (K : Instrument Y d) (y : Y) (ρ : JointOperator d w) :
    branchOperator (instrument memory K) y (flatten memory ρ) = flatten memory (K.branch y ρ) := by
  change (∑ k : Fin (K.rank y), memory.extend memory (K.kraus y k) * flatten memory ρ *
    (memory.extend memory (K.kraus y k))ᴴ) = flatten memory (K.branch y ρ)
  ext a b : 1
  simp only [Instrument.branch,flatten,Matrix.submatrix_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  let M := (K.kraus y k) ⊗ₖ (1 : Operator w)
  change ((M.submatrix memory.coordinates memory.coordinates) * ρ.submatrix memory.coordinates memory.coordinates *
    (M.submatrix memory.coordinates memory.coordinates)ᴴ) a b = (M*ρ*Mᴴ) (memory.coordinates a) (memory.coordinates b)
  simp only [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  rfl

end Joint

section Root

variable {X Ω E Y : Type} [Fintype X] [Fintype Ω] [Fintype E] [Fintype Y] {d : ℕ}
  (J : Instrument X d) (slots ref : ℕ) (P : Plan Ω E Y d)
local notation "M" => (retainedLayout J slots ref)
local notation "P₊" => (liftPlan J slots ref P)

private theorem unit_inj {k : ℕ} : Function.Injective (unitReference (d := k)) := by
  intro ρ σ eq
  ext a b : 1
  exact congrArg (fun X : JointOperator k 1 => X (a,0) (b,0)) eq

private theorem flat_cycle (ω : Ω) (e : E) (y : Option Y)
    (ρ : JointOperator d (retainedCount J slots ref)) :
    branchOperator (P₊.cycle ω) (e,y) (flatten M ρ) = flatten M ((P.cycle ω).branch (e,y) ρ) := by
  let wide : Operator (dim J slots ref) := flatten M ρ
  have eq := P₊.cycle_branch ω e y (unitReference wide)
  rw [Plan.terminal_branch] at eq
  simp only [unitReference_branch] at eq
  rw [unit_inj eq,P.cycle_branch,Plan.terminal_branch]
  change branchOperator (instrument M (P.repair ω e y)) ()
      (branchOperator (instrument M (P.reverse ω y)) ()
        (branchOperator (instrument M (P.trial ω)) y
          (branchOperator (instrument M (P.estimate ω)) e (flatten M ρ)))) = _
  simp only [flat_branch]

private theorem flat_cycles (ω : Ω) (k : ℕ) (hist : History E Y k)
    (ρ : JointOperator d (retainedCount J slots ref)) :
    branchOperator (P₊.runCycles ω k) hist (flatten M ρ) = flatten M ((P.runCycles ω k).branch hist ρ) := by
  induction k generalizing ρ with
  | zero =>
    cases hist
    let K := P₊.runCycles ω 0
    have h := (unitReference_branch K () (flatten M ρ)).symm.trans
      (P₊.prefix_zero_branch ω (unitReference (flatten M ρ)))
    rw [unit_inj h,P.prefix_zero_branch]
  | succ k ih =>
    obtain ⟨⟨e,y⟩,hist⟩ := hist
    let K := P₊.runCycles ω (k+1)
    let wide : Operator (dim J slots ref) := flatten M ρ
    let z : History E Y (k+1) := ((e,y),hist)
    have h := (unitReference_branch K z wide).symm.trans
      (P₊.prefix_succ_branch ω k (e,y) hist (unitReference wide))
    simp only [unitReference_branch] at h
    change branchOperator K z wide = _
    rw [unit_inj h]
    change branchOperator (P₊.runCycles ω k) hist (branchOperator (P₊.cycle ω) (e,y) (flatten M ρ)) = _
    rw [flat_cycle J slots ref P ω e y,ih,P.prefix_succ_branch]

private theorem flat_stopped (W : ℕ) [NeZero W] (z : StoppedOutcome Ω E Y W)
    (ρ : JointOperator d (retainedCount J slots ref)) :
    branchOperator (P₊.liveStopped W) z (flatten M ρ) = flatten M ((P.liveStopped W).branch z ρ) := by
  rcases z with ⟨ω,k,h,e⟩
  let wide : Operator (dim J slots ref) := flatten M ρ
  have eq := P₊.liveStopped_branch W ω k h e (unitReference wide)
  rw [Plan.liveStoppedAt_branch] at eq
  simp only [unitReference_branch] at eq
  have hEq := congrArg (fun Q : JointOperator (dim J slots ref) 1 =>
    Q.submatrix (fun a => (a,0)) (fun a => (a,0))) eq
  change branchOperator (P₊.liveStopped W) ⟨ω,k,h,e⟩ (flatten M ρ) =
      (W : ℝ)⁻¹ • branchOperator (P₊.estimate ω) e (branchOperator (P₊.runCycles ω k.val) h
        (branchOperator (P₊.root) ω (flatten M ρ))) at hEq
  rw [hEq,P.liveStopped_branch,Plan.liveStoppedAt_branch,flat_smul]
  change (W : ℝ)⁻¹ • branchOperator (instrument M (P.estimate ω)) e
      (branchOperator (P₊.runCycles ω k.val) h (branchOperator (instrument M P.root) ω (flatten M ρ))) = _
  rw [flat_branch M P.root]
  refine (congrArg (fun ρ' : Operator (dim J slots ref) => (W : ℝ)⁻¹ •
    branchOperator (instrument M (P.estimate ω)) e ρ') (flat_cycles J slots ref P ω k.val h (P.root.branch ω ρ))).trans ?_
  rw [flat_branch]

theorem root_branch_eq (W : ℕ) [NeZero W] (z : StoppedOutcome Ω E Y W) (ρ : Operator (dim J slots ref)) :
    branchOperator (P₊.liveStopped W) z ρ = branchOperator (instrument M (P.liveStopped W)) z ρ := by
  rw [← flat_inverse M ρ,flat_stopped,flat_branch]

open private OwfCommit.V19SourceInstrument.measured_eq_map_of_weighted from V19SourceInstrument

/-- The physically fieldwise-lifted stopped root has precisely the same
joint label and posterior as lifting its complete instrument. -/
theorem root_measured_eq (W : ℕ) [NeZero W] (ρ : State (dim J slots ref)) :
    V19RecorderInstrument.measured (P₊.liveStopped W) ρ =
      V19RecorderInstrument.measured (instrument M (P.liveStopped W)) ρ := by
  let K := instrument M (P.liveStopped W)
  change V19RecorderInstrument.measured (P₊.liveStopped W) ρ =
    (Quantum.law K ρ).map (fun z => (z,Quantum.posterior K ρ z))
  apply OwfCommit.V19SourceInstrument.measured_eq_map_of_weighted
  intro z
  exact (Quantum.posterior_weight K ρ z).trans (root_branch_eq J slots ref P W z ρ.density).symm

end Root

section Programs

open V19HeavyParentInstrument

private theorem program_terminal_eq {C : Circuit} {Y : Type} [Fintype Y] (D : Recording C)
    (P : Program (MaskRoute C) C.memory) (abort : Y)
    (T U : Transcript → Message → C.Control → Instrument Y C.memory)
    (ρ : State C.memory) (saved : D.Memory)
    (same : ∀ t m c r, Quantum.law (T t m c) r = Quantum.law (U t m c) r) :
    (Quantum.law (withTerminal abort T P).instrument ρ).map (withTerminal abort T P).report =
      (Quantum.law (withTerminal abort U P).instrument ρ).map (withTerminal abort U P).report := by
  rw [← Program.run_labels,← Program.run_labels,
    withTerminal_law D abort T P ρ saved,withTerminal_law D abort U P ρ saved]
  apply congrArg (PMF.bind _)
  funext x
  rcases x with _ | x
  · rfl
  · exact same x.transcript x.packet x.control x.state

end Programs

section Native

open V19PublicKey V19HeavyParentInstrument V19HeavyClockedOpening
open private OwfCommit.V19HeavyCutLaw.recording from V19HeavyCutLaw
open private OwfCommit.V19HeavyPreparation.atMask OwfCommit.V19HeavyPreparation.afterStop_law from V19HeavyPreparation
open private OwfCommit.V19HeavyReadout.freshBasis from V19HeavyReadout

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d) (C : Circuit) (n : ℕ)
private abbrev A := V19Grid.schedule I.wire f
private abbrev Copy := Fin ((A I f).copies.count n)
private abbrev Comp := Fin ((A I f).componentsPred n+1)
private abbrev Sites := V19ProtectedMiss.sitesAt I f n
private abbrev Indices := V19ProtectedMiss.indicesAt n
private abbrev Seeds (b : ℕ) := 2^V19SourceExtraction.fingerprintBits (d n) b
variable (normal : (A I f).normal n = true) {Ω E : Type} [Fintype Ω] [Fintype E]
  (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (positive : 1 ≤ n) (L : V19InstrumentReflection.Implementation C) (negate : Bool)
  (blank : Fin C.memory) (W : ℕ) [NeZero W]
local notation "F₀" => (V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W)
local notation "anchor" => (V19HeavyCommonWorkspace.atPrefix F₀ none)

variable (b : ℕ) {padded estimates T : ℕ} [Nonempty (Fin padded)] [Nonempty (Fin T)]
  (ref : ℕ) (reference : Fin ref)
local instance : Nonempty (Fin (Seeds (d := d) n b)) := ⟨⟨0,by positivity⟩⟩
private abbrev Raw := V19RawSource.Raw T padded estimates (Seeds (d := d) n b) (Indices n) (2^b)
local notation "slots" => (V19HeavyBankSize.capacity I f n T)
local notation "layout" => (retainedLayout anchor slots ref)
local notation "outLayout" => (Layout.product C.output (retainedCount anchor slots ref))
local notation "bankBlank" => (retainedBlank anchor slots ref reference)
local notation "C₊" => (circuit C layout outLayout bankBlank)
private def packedBlank {m w : ℕ} (coords : Layout m w) (a : Fin m) (s : Fin w) : Fin coords.dim :=
  coords.coordinates.symm (a,s)
local notation "memBlank" => (packedBlank layout blank bankBlank)
local notation "L₊" => (V19HeavyWorkspaceReflection.implementation C layout outLayout bankBlank L)
local notation "R₀" => (V19Abort.rule I.wire f)

variable (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : Copy I f n → Transcript → C.Control →
    V19HeavyCyclicOperations.Repair (d := d) n b (estimates := estimates) (padded := padded) (C.memory *
      InstrumentDilation.workspace (V19HeavyCommonWorkspace.atPrefix
        (V19HeavySharedRecorder.family I f C n normal factory positive L negate blank W) none)))
  (init : Copy I f n → Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates))
  (prefixOps : Copy I f n → Transcript → C.Control →
    Operations (Sites I f n) padded C.memory estimates (Seeds (d := d) n b) (Indices n) (2^b) (Bits (d n)))

local notation "root₀" => (fun i t m c (_ : Raw (d := d) n b (T := T) (padded := padded) (estimates := estimates)) => factory i t m c)
local notation "factory₊" => (fun i t m c => liftPlan anchor slots ref (factory i t m c))
local notation "ops₊" => (V19HeavyCyclicOperations.operations I f C n normal factory positive L negate blank W b slots ref reference estimate repair)
local notation "root₊" => (V19HeavyReachableWindow.rootFamily I f C n normal factory positive L negate blank W b slots ref root₀)
local notation "D₊" => (OwfCommit.V19HeavyCutLaw.recording I f C₊ n normal ops₊ init root₊ (W := W))
local notation "finish₊" => (V19HeavyCutLaw.finish I f C₊ n normal ops₊ init root₊ positive L₊ negate (W := W))
local notation "finish₀" => (V19HeavyCutLaw.finish I f C n normal prefixOps init root₀ positive L negate (W := W))
local notation "drop" => (V19HeavyReachedReadout.reduceSourceRow I f C n normal factory positive L negate blank W b slots ref reference estimate repair init prefixOps)

omit [Nonempty (Fin T)] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem terminal_recompiled (i : Copy I f n) (t : Transcript) (mask : Message) (ctrl : C.Control)
    (ρ : State (dim anchor slots ref)) :
    Quantum.law (OwfCommit.V19HeavyPreparation.atMask I f C₊ n normal factory₊ positive L₊ negate memBlank W i t mask ctrl) ρ =
      Quantum.law (V19HeavyReflectedMarginal.atMaskRecompiled I f C layout outLayout bankBlank n i L negate positive
        normal factory memBlank W t mask ctrl) ρ := by
  rw [OwfCommit.V19HeavyPreparation.atMask,V19HeavyReflectedMarginal.atMaskRecompiled,
    OwfCommit.V19HeavyPreparation.afterStop_law,OwfCommit.V19HeavyPreparation.afterStop_law]
  rw [root_measured_eq anchor slots ref (factory i t mask ctrl) W ρ]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The actual large guarded finish and its actual reduced continuation
have the same jointly encoded opening and abort distribution. -/
theorem finish_encoded (c : Comp I f n) (i : Copy I f n) (p : Row (D₊ c)) :
    (finish₊ c i (some p)).map (V19HeavyFreshTrial.encode I f n i normal) =
      (finish₀ c i (some (drop c p))).map (V19HeavyFreshTrial.encode I f n i normal) := by
  let TX := OwfCommit.V19HeavyPreparation.atMask I f C₊ n normal factory₊ positive L₊ negate memBlank W i
  let TY := V19HeavyReflectedMarginal.atMaskRecompiled I f C layout outLayout bankBlank n i L negate positive
    normal factory memBlank W
  let Dbridge : Recording C₊ := ⟨Unit,(),fun _ _ _ _ => V19ScheduledRecorder.idle (),none⟩
  let sourceRow : Row Dbridge := ⟨p.transcript,p.control,p.state,()⟩
  let log := (drop c p).memory
  have small := V19HeavyReflectedMarginal.source_finish I f C layout outLayout bankBlank n i L negate positive normal
    factory memBlank W Dbridge (T := T) (sites := Sites I f n) (padded := padded) (estimates := estimates)
    (seeds := Seeds (d := d) n b) (indices := Indices n) (fingerprints := 2^b) prefixOps init c (fun _ => log) sourceRow
  refine Eq.trans ?_ small
  have big := V19HeavyPreparation.instrument_law I f C₊ n normal factory₊ positive L₊ negate memBlank W ops₊ init c i p
  refine big.symm.trans ?_
  unfold V19HeavyPreparation.instrument V19HeavyPreparation.program
  rw [V19HeavyWitnessInstrument.law_readout]
  change (Quantum.law (withTerminal none TX (atCopy I f C₊ n normal i (some (p.transcript,p.control)))).instrument p.state).map
      (withTerminal none TX (atCopy I f C₊ n normal i (some (p.transcript,p.control)))).report =
    (Quantum.law (withTerminal none TY (atCopy I f C₊ n normal i (some (p.transcript,p.control)))).instrument p.state).map
      (withTerminal none TY (atCopy I f C₊ n normal i (some (p.transcript,p.control)))).report
  exact program_terminal_eq Dbridge (atCopy I f C₊ n normal i (some (p.transcript,p.control))) none TX TY p.state ()
    (terminal_recompiled I f C n normal factory positive L negate blank W (T := T) ref reference i)

include prefixOps in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
/-- The concrete recorder satisfies the exact public source-readout
predicate on the enlarged circuit, including failed source estimates. -/
theorem readout (c : Comp I f n) (i : Copy I f n) :
    V19HeavyReadout.Readout I f C₊ n normal b ops₊ init root₊ positive L₊ negate c i (W := W) := by
  intro p reached out captured site
  let localOps := ops₊ i p.transcript p.control
  let observed := V19HeavyReachedReadout.physicalObservation I f C n normal factory positive L negate blank W b slots ref
    reference estimate repair i p.transcript p.control site out
  have read : (OwfCommit.V19HeavyReadout.freshBasis I f C₊ n b localOps out).map
      (V19HeavyReadout.basisObservation I f C₊ n b localOps site) = observed := by
    unfold observed V19HeavyReachedReadout.physicalObservation OwfCommit.V19HeavyReadout.freshBasis
    cases term : out.terminal with
    | none => simp [PMF.pure_map,V19HeavyReadout.basisObservation]
    | some z =>
      obtain ⟨_,ρ⟩ := z
      simp [PMF.map_comp,V19HeavyReadout.basisObservation,Function.comp_def,localOps]
      rfl
  rw [read]
  have physical := V19HeavyReachedReadout.observation I f C n normal factory positive L negate blank W b slots ref
    reference estimate repair init prefixOps c i p reached (V19HeavyBankSize.fits I f n T normal i) out captured site
  rw [show observed = _ from physical]
  let handoff := V19HeavyCapturedCut.handoff I f C₊ n normal ops₊ init root₊ c i p out (W := W)
  cases term : out.terminal with
  | none =>
    have abort : handoff = none := by
      unfold handoff V19HeavyCapturedCut.handoff
      rw [term]
      rfl
    have small : V19HeavyReachedReadout.reducedHandoff I f C n normal factory positive L negate blank W b slots ref
        reference estimate repair init prefixOps c i p out = none := by
      change handoff.map (drop c) = none
      rw [abort]
      rfl
    change ((finish₊ c i handoff).map _) = _
    rw [abort,V19HeavyCapturedCut.finish_none I f C₊ n normal ops₊ init root₊ positive L₊ negate c i,
      small,V19HeavyCapturedCut.finish_none I f C n normal prefixOps init root₀ positive L negate c i]
    simp [PMF.pure_map,V19HeavyReportCount.observation]
  | some z =>
    obtain ⟨e,ρ⟩ := z
    let q : Row (D₊ c) := { p with state := ρ, memory := {p.memory with
      sources := Function.update p.memory.sources i (V19RawSource.blank (V19RawSource.rawLog out))} }
    have keep : handoff = some q := by
      unfold handoff V19HeavyCapturedCut.handoff
      rw [term]
      rfl
    have small : V19HeavyReachedReadout.reducedHandoff I f C n normal factory positive L negate blank W b slots ref
        reference estimate repair init prefixOps c i p out = some (drop c q) := by
      change handoff.map (drop c) = some (drop c q)
      rw [keep]
      rfl
    have clocked := V19HeavyReachedReadout.before_clock I f C n normal factory positive L negate blank W b slots ref
      reference estimate repair init c i reached
    change ((finish₊ c i handoff).map _) = _
    rw [keep,small]
    rw [← observation_law I f C₊ n normal ops₊ init root₊ positive L₊ negate c i q clocked site,
      finish_encoded I f C n normal factory positive L negate blank W b ref reference estimate repair init prefixOps c i q]
    exact observation_law I f C n normal prefixOps init root₀ positive L negate c i (drop c q) clocked site

end Native

end
end OwfCommit.V19HeavyNativeReadout
