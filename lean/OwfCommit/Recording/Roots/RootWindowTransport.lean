import OwfCommit.Recording.HeavySources.InstalledEstimate
import OwfCommit.Recording.Roots.RootBankResetReference

/-! Preserve the real root checkpoint score while a private bank is
refreshed. The ledger of earlier words and the public mask are classical. -/
namespace OwfCommit.RootWindowTransport

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments RecorderInstrument
open SourceRootReadout PublicHashKey HeavyWorkspaceSender CompilerTarget
open scoped Classical ENNReal ComplexOrder
noncomputable section

open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.HeavyWorkspaceSender.density_injective from OwfCommit.Recording.HeavySources.WorkspaceSender
open private OwfCommit.HeavyInstalledEstimate.NativeTransport.fair_reduce
  from OwfCommit.Recording.HeavySources.InstalledEstimate

section Checkpoint

variable {Ω : Type} [Fintype Ω] {d : ℕ}

/-- An erased instrument is a channel. The normalization comes from the
whole family of root outcomes, with their original Born weights. -/
def erasedState (root : Instrument Ω d) (ρ : State d) : State d where
  density := ∑ ω, branchOperator root ω ρ.density
  positive := by
    apply Matrix.posSemidef_sum
    intro ω _
    apply Matrix.posSemidef_sum
    intro k _
    exact ρ.positive.mul_mul_conjTranspose_same (root.kraus ω k)
  normalized := by
    have total := root.sum_branch_trace (unitReference ρ.density)
    simp only [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference] at total
    rw [Matrix.trace_sum,total,ρ.normalized]

theorem erasedState_density (root : Instrument Ω d) (ρ : State d) :
    (erasedState root ρ).density = ∑ ω, branchOperator root ω ρ.density := rfl

/-- The checkpoint only needs the input to the scored continuation. A
private register may change, even if initially entangled with that input. -/
theorem checkpoint_of_marginal {m : ℕ} (root : Instrument Ω d) (ρ : State d)
    (reduce : State d → State m) (E : Operator d) (B : Operator m)
    (score : ∀ s : State d, OpeningHybrid.born E s.density = OpeningHybrid.born B (reduce s).density)
    (same : reduce (erasedState root ρ) = reduce ρ) :
    OpeningHybrid.born E (∑ ω, branchOperator root ω ρ.density) = OpeningHybrid.born E ρ.density := by
  change OpeningHybrid.born E (erasedState root ρ).density = _
  rw [score,score,same]

theorem checkpoint_of_density {m w : ℕ} (layout : Layout m w) (root : Instrument Ω layout.dim)
    (ρ : State layout.dim) (E : Operator layout.dim) (B : Operator m)
    (score : ∀ s : State layout.dim,
      OpeningHybrid.born E s.density = OpeningHybrid.born B (layout.reducedState s).density)
    (same : layout.reduce (∑ ω, branchOperator root ω ρ.density) = layout.reduce ρ.density) :
    OpeningHybrid.born E (∑ ω, branchOperator root ω ρ.density) = OpeningHybrid.born E ρ.density := by
  apply checkpoint_of_marginal root ρ layout.reducedState E B score
  exact OwfCommit.HeavyWorkspaceSender.density_injective same

end Checkpoint

section Native

variable {F : NativeTargetHash.Family} {w : ℕ} {len : ℕ → ℕ} (I : Index F) (f : FunctionFamily len)
  (C : Circuit) (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
  (n : ℕ)

private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev R := ExchangeGrammar.rule I.wire f
local notation "C₊" => (circuit C memory opening blank)

variable (normal : (A I f).normal n = true) (c : Fin ((A I f).componentsPred n+1))
  (i : Fin ((A I f).copies.count n)) (negate : Bool)
  (t : Transcript) (mask : Message) (ctrl : C.Control)

private abbrev baseEffect := GuessEffect.binaryEffect (C := C) I f n (R I f) negate normal c i t mask ctrl
private abbrev heldEffect := GuessEffect.binaryEffect (C := C₊) I f n (R I f) negate normal c i t mask ctrl

/-- The actual post-mask coherent/measured guessing law depends only on
the reduced sender state, including the remaining native interaction. -/
theorem binaryEffect_reduce (ρ : State memory.dim) :
    OpeningHybrid.born (heldEffect I f C memory opening blank n normal c i negate t mask ctrl) ρ.density =
      OpeningHybrid.born (baseEffect I f C n normal c i negate t mask ctrl) (memory.reducedState ρ).density := by
  let row : SourceGuessEffect.Mask C₊ := ⟨t,mask,ctrl,ρ⟩
  have law := OwfCommit.HeavyInstalledEstimate.NativeTransport.fair_reduce
    C memory opening blank n I f normal c i negate row
  exact (GuessEffect.binaryEffect_atom (C := C₊) I f n (R I f) negate normal c i t mask ctrl ρ).symm.trans
    ((congrArg CompilerTarget.probability law).trans
      (GuessEffect.binaryEffect_atom (C := C) I f n (R I f) negate normal c i t mask ctrl (memory.reducedState ρ)))

/-- A real root preparation may reset its retained workspace. If the
physical channel preserves the reduced sender state, its entrance is free
for the actual guessing effect in the public repair bound. -/
theorem native_checkpoint_of_marginal {Ω : Type} [Fintype Ω] (root : Instrument Ω memory.dim)
    (ρ : State memory.dim)
    (same : memory.reduce (∑ ω, branchOperator root ω ρ.density) = memory.reduce ρ.density) :
    OpeningHybrid.born (heldEffect I f C memory opening blank n normal c i negate t mask ctrl)
      (∑ ω, branchOperator root ω ρ.density) =
      OpeningHybrid.born (heldEffect I f C memory opening blank n normal c i negate t mask ctrl) ρ.density :=
  checkpoint_of_density memory root ρ _ _ (binaryEffect_reduce I f C memory opening blank n normal c i negate t mask ctrl) same

/-- Apply marginal preservation directly on the two-bank sender used by
the public compiler. No separability between the banks is required. -/
theorem native_checkpoint_of_nested_marginal {v : ℕ} {Ω : Type} [Fintype Ω]
    (sourceMemory : Layout (circuit C memory opening blank).memory v)
    (sourceOpening : Layout (circuit C memory opening blank).output v) (sourceBlank : Fin v)
    (root : Instrument Ω sourceMemory.dim)
    (ρ : State sourceMemory.dim)
    (same : memory.reduce (sourceMemory.reduce (∑ ω, branchOperator root ω ρ.density)) =
      memory.reduce (sourceMemory.reduce ρ.density)) :
    let E := GuessEffect.binaryEffect (C := circuit (circuit C memory opening blank) sourceMemory sourceOpening sourceBlank)
      I f n (R I f) negate normal c i t mask ctrl
    OpeningHybrid.born E (∑ ω, branchOperator root ω ρ.density) = OpeningHybrid.born E ρ.density := by
  intro E
  apply checkpoint_of_marginal root ρ (fun x => memory.reducedState (sourceMemory.reducedState x)) E
    (baseEffect I f C n normal c i negate t mask ctrl)
  · intro x
    exact (binaryEffect_reduce I f (circuit C memory opening blank) sourceMemory sourceOpening sourceBlank
      n normal c i negate t mask ctrl x).trans
      (binaryEffect_reduce I f C memory opening blank n normal c i negate t mask ctrl (sourceMemory.reducedState x))
  · exact OwfCommit.HeavyWorkspaceSender.density_injective same

end Native

section Reset

open RetainedWorkspace

/-- The reset after root preparation preserves the tested marginal on
each branch of the outer lifted instrument. The old root trial workspace
is discarded, while this calculation retains the actual root outcome. -/
theorem afterRoot_lifted_reduce {d w : ℕ} {X Ω : Type} [Fintype X] [Fintype Ω]
    (J : Instrument X d) (slots ref : ℕ) (sourceMemory : Layout (dim J slots ref) w)
    (prepare : Instrument Ω (dim J slots ref)) (ω : Ω) (ρ : Operator sourceMemory.dim) :
    (retainedLayout J slots ref).reduce (sourceMemory.reduce
      (branchOperator (instrument sourceMemory (RootBankReset.afterRoot J slots ref prepare)) ω ρ)) =
        (retainedLayout J slots ref).reduce (branchOperator prepare ω (sourceMemory.reduce ρ)) := by
  rw [reduce_branch]
  exact RootBankResetReference.afterRoot_reduce J slots ref prepare ω (sourceMemory.reduce ρ)

variable {F : NativeTargetHash.Family} {len : ℕ → ℕ} (I : Index F) (f : FunctionFamily len)
  (C : Circuit) {X Ω : Type} [Fintype X] [Fintype Ω] (J : Instrument X C.memory)
  (slots ref : ℕ) (reference : Fin ref)

local notation "L₀" => (retainedLayout J slots ref)
local notation "C₁" => (retainedCircuit C J slots ref reference)

variable (n : ℕ) (normal : (A I f).normal n = true) (c : Fin ((A I f).componentsPred n+1))
  (i : Fin ((A I f).copies.count n)) (negate : Bool) (t : Transcript) (mask : Message) (ctrl : C.Control)

/-- The score condition consumed by `entrance_zero_of_score` follows
for the actual reset and outer lifting, from the original preparation's
preservation of the scored sender marginal. -/
theorem afterRoot_native_checkpoint {w : ℕ} (sourceMemory : Layout (dim J slots ref) w)
    (sourceOpening : Layout (C.output * retainedCount J slots ref) w) (sourceBlank : Fin w)
    (prepare : Instrument Ω (dim J slots ref)) (ρ : State sourceMemory.dim)
    (preserved : (L₀).reduce (∑ ω, branchOperator prepare ω (sourceMemory.reduce ρ.density)) =
      (L₀).reduce (sourceMemory.reduce ρ.density)) :
    let root := instrument sourceMemory (RootBankReset.afterRoot J slots ref prepare)
    let E := GuessEffect.binaryEffect (C := circuit (retainedCircuit C J slots ref reference)
      sourceMemory sourceOpening sourceBlank) I f n (R I f) negate normal c i t mask ctrl
    OpeningHybrid.born E (∑ ω, branchOperator root ω ρ.density) = OpeningHybrid.born E ρ.density := by
  dsimp only
  apply native_checkpoint_of_nested_marginal I f C (L₀) (Layout.product C.output (retainedCount J slots ref))
    (retainedBlank J slots ref reference) n normal c i negate t mask ctrl sourceMemory sourceOpening sourceBlank
    (instrument sourceMemory (RootBankReset.afterRoot J slots ref prepare)) ρ
  erw [sourceMemory.reduce_sum,(L₀).reduce_sum,← preserved,(L₀).reduce_sum]
  exact Finset.sum_congr rfl fun ω _ => afterRoot_lifted_reduce J slots ref sourceMemory
    prepare ω ρ.density

end Reset

section Probe

open SourceStopExecution RetainedWorkspace HeavyHistoryWorkspace HeavySlotRotation
open private OwfCommit.RecorderInstrument.keepLabel OwfCommit.RecorderInstrument.keepLabel_at
  OwfCommit.RecorderInstrument.trace_unit from OwfCommit.Recording.RecorderInstrument
open private OwfCommit.HeavyPhysicalRoot.shift_blank from OwfCommit.Recording.HeavySources.PhysicalRoot
open private OwfCommit.HeavyReachableWindow.unit_injective
  OwfCommit.HeavyReachableWindow.blank_smul from OwfCommit.Recording.HeavySources.ReachableWindow
open private OwfCommit.HeavySlotRotation.frame_front from OwfCommit.Recording.HeavySources.SlotRotation

variable {Y Ω E : Type} [Fintype Y] [Fintype Ω] [Fintype E] {d : ℕ}
  (J : Instrument (Option Y) d) (slots ref : ℕ) [NeZero slots]

private abbrev Bank := dim J slots ref
private abbrev U := fixedForward J slots ref
private abbrev V := advanceGate J slots ref
private abbrev Window := HeavyPhysicalRoot.Window J slots ref

variable (prepare : Instrument Ω d) (estimate : Ω → Instrument E d)
  (repair : Ω → E → Operator (Bank J slots ref) → Instrument Unit (d * InstrumentDilation.workspace J))

private abbrev P := HeavyPhysicalRoot.plan J slots ref prepare estimate repair

/-- Uncompute the actual terminal trial, keeping its observed word. -/
def uncomputeTrial (ω : Ω) : Instrument (Option Y) (Bank J slots ref) :=
  OwfCommit.RecorderInstrument.keepLabel ((P J slots ref prepare estimate repair).trial ω)
    ((P J slots ref prepare estimate repair).reverse ω)

private theorem measure_decider {Z : Type} [Fintype Z] {m q : ℕ} (K : unitaryGroup (Fin m) ℂ)
    (read : Fin m → Z) (a : Z) (ρ : JointOperator m q) {left right : DecidableEq Z} :
    (@GroupedRepair.measure m Z _ left K read).branch a ρ =
      (@GroupedRepair.measure m Z _ right K read).branch a ρ := by
  rw [show left = right from Subsingleton.elim _ _]

set_option maxHeartbeats 1000000 in
theorem uncomputeTrial_branch (ω : Ω) (a : Option Y) {q : ℕ} (ρ : JointOperator (Bank J slots ref) q) :
    (uncomputeTrial J slots ref prepare estimate repair ω).branch a ρ =
      (fixedCycle J slots ref Option.join).branch a ρ := by
  rw [uncomputeTrial,OwfCommit.RecorderInstrument.keepLabel_at]
  simp only [P,HeavyPhysicalRoot.plan,RecorderRepairCost.basisPlan,Plan.ofBasisTrials,
    preparedRead_branch,reverse_applyGate,fixedCycle]
  exact measure_decider (U J slots ref) (Option.join ∘ fixedRead J slots ref) a ρ

/-- The gate, measured word, and inverse act on the same workspace,
even with an arbitrary entangled reference. -/
theorem uncomputeTrial_physical (ω : Ω) (a : Option Y) {q : ℕ} (ρ : JointOperator (Bank J slots ref) q) :
    (uncomputeTrial J slots ref prepare estimate repair ω).branch a ρ =
      (reverseGate (U J slots ref)).branch ()
        ((Quantum.measure (HeavyPhysicalRoot.read J slots ref)).branch a
          ((applyGate (U J slots ref)).branch () ρ)) := by
  rw [uncomputeTrial,OwfCommit.RecorderInstrument.keepLabel_at,HeavyPhysicalRoot.trial_branch]
  rfl

private theorem uncomputeTrial_operator (ω : Ω) (a : Option Y) (ρ : Operator (Bank J slots ref)) :
    branchOperator (uncomputeTrial J slots ref prepare estimate repair ω) a ρ =
      branchOperator (fixedCycle J slots ref Option.join) a ρ := by
  apply OwfCommit.HeavyReachableWindow.unit_injective
  rw [← unitReference_branch, ← unitReference_branch, uncomputeTrial_branch]

/-- Undoing the rotation frame after the physical read changes only the
selected logical slot and the sender. -/
theorem uncomputeTrial_restore (ω : Ω) (a : Option Y) (k : ℕ) (fits : k < slots)
    (ρ : Operator (Bank J slots ref)) :
    rearrange J slots ref (frame slots k).symm
      (branchOperator (uncomputeTrial J slots ref prepare estimate repair ω) a
        (rearrange J slots ref (frame slots k) ρ)) =
      branchOperator (HeavyCoarseCycle.onSlotCycle J slots ref ⟨k,fits⟩ Option.join) a ρ := by
  rw [uncomputeTrial_operator]
  have localEq := fixedCycle_branch J slots ref Option.join a
    (unitReference (rearrange J slots ref (frame slots k) ρ))
  simp only [unitReference_branch] at localEq
  rw [OwfCommit.HeavyReachableWindow.unit_injective localEq,
    coarse_rearrange,OwfCommit.HeavySlotRotation.frame_front slots k fits,rearrange_trans]
  simp

theorem uncomputeTrial_restore_spectator (ω : Ω) (a : Option Y) (k : ℕ) (fits : k < slots)
    (ρ : Operator (Bank J slots ref)) (j : Fin slots) (other : j.val ≠ k) (blank : BlankAt J slots ref j ρ) :
    BlankAt J slots ref j (rearrange J slots ref (frame slots k).symm
      (branchOperator (uncomputeTrial J slots ref prepare estimate repair ω) a
        (rearrange J slots ref (frame slots k) ρ))) := by
  rw [uncomputeTrial_restore J slots ref prepare estimate repair ω a k fits]
  exact HeavyCoarseCycle.onSlot_preserves_blank J slots ref _
    (fun h => other (congrArg Fin.val h)) Option.join a ρ blank

/-- Move the next blank slot to the front after the measured trial. -/
def returnTrial (ω : Ω) : Instrument (Option Y) (Bank J slots ref) :=
  preparedRead (V J slots ref) (uncomputeTrial J slots ref prepare estimate repair ω)

theorem returnTrial_branch (ω : Ω) (a : Option Y) {q : ℕ} (ρ : JointOperator (Bank J slots ref) q) :
    (returnTrial J slots ref prepare estimate repair ω).branch a ρ =
      (continuing J slots ref Option.join).branch a ρ := by
  rw [returnTrial,continuing,preparedRead_branch,preparedRead_branch,uncomputeTrial_branch]

theorem returnTrial_window (ω : Ω) (a : Option Y) (used : ℕ) (ρ : Operator (Bank J slots ref))
    (ready : Window J slots ref used ρ) :
    Window J slots ref (used+1) (branchOperator (returnTrial J slots ref prepare estimate repair ω) a ρ) := by
  intro j live
  let prev : Fin slots := ⟨j.val+1,by omega⟩
  have different : prev ≠ 0 := by
    intro same
    have impossible := congrArg Fin.val same
    simp [prev] at impossible
  have readyPrev : BlankAt J slots ref prev ρ := ready prev (by change j.val+1+used < slots; omega)
  have readBlank := HeavyCoarseCycle.onSlot_preserves_blank J slots ref 0 different Option.join a ρ readyPrev
  have factor := returnTrial_branch J slots ref prepare estimate repair ω a (unitReference ρ)
  rw [continuing,preparedRead_branch,fixedCycle_branch] at factor
  simp only [unitReference_branch] at factor
  rw [OwfCommit.HeavyReachableWindow.unit_injective factor]
  exact OwfCommit.HeavyPhysicalRoot.shift_blank J slots ref _ rfl readBlank

variable (T : ℕ) [NeZero T]

/-- Keep the uniform stop, previous history and measured word, then
uncompute and advance the terminal slot without running a repair. -/
def returningLookahead : Instrument (Outcome Ω E Y T) (Bank J slots ref) :=
  preparedRead (V J slots ref)
    (OwfCommit.RecorderInstrument.keepLabel ((P J slots ref prepare estimate repair).lookahead T)
      (fun z => (P J slots ref prepare estimate repair).reverse z.1 z.2.2.2.2))

theorem returningLookahead_branch (ω : Ω) (j : Fin T) (h : History E Y j.val) (e : E) (a : Option Y) {q : ℕ}
    (ρ : JointOperator (Bank J slots ref) q) :
    (returningLookahead J slots ref prepare estimate repair T).branch ⟨ω,j,h,e,a⟩ ρ =
      (returnTrial J slots ref prepare estimate repair ω).branch a
        (((P J slots ref prepare estimate repair).liveStopped T).branch ⟨ω,j,h,e⟩ ρ) := by
  rw [returningLookahead,returnTrial,preparedRead_branch,preparedRead_branch,
    OwfCommit.RecorderInstrument.keepLabel_at,uncomputeTrial,OwfCommit.RecorderInstrument.keepLabel_at,
    ← Plan.liveProbe_branch_eq_lookahead,Plan.liveProbe_after_stop]

theorem returningLookahead_law (ρ : State (Bank J slots ref)) :
    Quantum.law (returningLookahead J slots ref prepare estimate repair T) ρ =
      Quantum.law ((P J slots ref prepare estimate repair).lookahead T) ρ := by
  ext z
  rw [Quantum.law_apply,Quantum.law_apply]
  have same : ((returningLookahead J slots ref prepare estimate repair T).branch z (unitReference ρ.density)).trace =
      (((P J slots ref prepare estimate repair).lookahead T).branch z (unitReference ρ.density)).trace := by
    rw [returningLookahead,preparedRead_trace,OwfCommit.RecorderInstrument.keepLabel_at,
      OwfCommit.RecorderInstrument.trace_unit]
  simp only [unitReference_branch] at same
  have equal := congrArg (fun x : ℂ => ENNReal.ofReal x.re) same
  simpa only [OwfCommit.SourceRootReadout.trace_unitReference,branchOperator] using equal

open private OwfCommit.HeavyPhysicalRoot.stopped_window OwfCommit.HeavyPhysicalRoot.plan_window_steps
  from OwfCommit.Recording.HeavySources.PhysicalRoot

theorem returningLookahead_window (used : ℕ) (ρ : State (Bank J slots ref))
    {z : Outcome Ω E Y T} {σ : State (Bank J slots ref)}
    (seen : (z,σ) ∈ (PreKeyInstrument.measured (returningLookahead J slots ref prepare estimate repair T) ρ).support)
    (ready : Window J slots ref used ρ.density) : Window J slots ref (used+z.2.1.val+1) σ.density := by
  rcases z with ⟨ω,j,h,e,a⟩
  rw [PreKeyInstrument.measured_posterior _ _ seen]
  have factor := returningLookahead_branch J slots ref prepare estimate repair T ω j h e a (unitReference ρ.density)
  simp only [unitReference_branch] at factor
  have stopped := OwfCommit.HeavyPhysicalRoot.stopped_window J slots ref (P J slots ref prepare estimate repair)
    (OwfCommit.HeavyPhysicalRoot.plan_window_steps J slots ref prepare estimate repair) T ⟨ω,j,h,e⟩ used _ ready
  have next := returnTrial_window J slots ref prepare estimate repair ω a (used+j.val) _ stopped
  intro k live
  apply OwfCommit.HeavyReachableWindow.blank_smul
  rw [OwfCommit.HeavyReachableWindow.unit_injective factor]
  exact next k live

theorem returningLookahead_next_blank (used : ℕ) (fit : used+T < slots) (ρ : State (Bank J slots ref))
    {z : Outcome Ω E Y T} {σ : State (Bank J slots ref)}
    (seen : (z,σ) ∈ (PreKeyInstrument.measured (returningLookahead J slots ref prepare estimate repair T) ρ).support)
    (ready : Window J slots ref used ρ.density) : BlankAt J slots ref 0 σ.density := by
  apply returningLookahead_window J slots ref prepare estimate repair T used ρ seen ready 0
  have h := z.2.1.isLt
  change 0 + (used + z.2.1.val + 1) < slots
  omega

end Probe

end
end OwfCommit.RootWindowTransport
