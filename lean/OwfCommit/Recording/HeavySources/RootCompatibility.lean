import OwfCommit.Recording.HeavySources.OpeningMap
import OwfCommit.Recording.HeavySources.OperationalRecorder
import OwfCommit.Recording.RecorderRepairCost

/-! The exact trace identity required by root repair forces a projective
measurement on the full working register. Agreement with native words at
the stopped posterior is a separate law. -/
namespace OwfCommit.HeavyRootCompatibility

open ClassicalInteraction Matrix ProverInstruments RecorderInstrument
open SourceRootReadout SourceStopExecution NativeSenderOpening PublicHashKey HeavyWorkspaceSender
open TrialDilation (effect)
open scoped Classical ENNReal Kronecker
noncomputable section

open private OwfCommit.RetainedWorkspace.branchTrace from OwfCommit.Simulation.RetainedWorkspace
open private OwfCommit.SourceRootReadout.trace_unitReference from OwfCommit.Recording.SourceRootReadout
open private OwfCommit.GroupedRepair.gram OwfCommit.GroupedRepair.select
  OwfCommit.GroupedRepair.select_star from OwfCommit.Recording.GroupedRepair

section Effects

variable {d : ℕ}

private theorem trace_separates (E F : Operator d)
    (equal : ∀ ρ : Operator d, (E * ρ).trace = (F * ρ).trace) : E = F := by
  ext i j : 1
  simpa [Matrix.trace_mul_single] using equal (Matrix.single j i (1 : ℂ))

private theorem trace_effect {X : Type} [Fintype X] (J : Instrument X d) (x : X) (ρ : Operator d) :
    (J.branch x (unitReference ρ)).trace = (effect J x * ρ).trace := by
  rw [unitReference_branch,OwfCommit.SourceRootReadout.trace_unitReference,
    OwfCommit.RetainedWorkspace.branchTrace]

private theorem measure_effect {X : Type} [Fintype X] [DecidableEq X]
    (U : unitaryGroup (Fin d) ℂ) (read : Fin d → X) (x : X) :
    effect (GroupedRepair.measure U read) x = GroupedRepair.projector U read x := by
  change (∑ _ : Fin 1, (GroupedRepair.projector U read x)ᴴ * GroupedRepair.projector U read x) = _
  rw [Fintype.sum_unique,OwfCommit.GroupedRepair.gram]

/-- Equality of trial traces on the whole register forces equality of
effects with the physical pulled-back projectors. -/
theorem effect_of_trialTrace {X : Type} [Fintype X] [DecidableEq X]
    (J : Instrument X d) (U : unitaryGroup (Fin d) ℂ) (read : Fin d → X) (x : X)
    (law : ∀ ρ : JointOperator d 1,
      (J.branch x ρ).trace = ((GroupedRepair.measure U read).branch x ρ).trace) :
    effect J x = GroupedRepair.projector U read x := by
  apply trace_separates
  intro ρ
  simpa only [trace_effect,measure_effect] using law (unitReference ρ)

theorem effect_projective {C Ω E X : Type} [Fintype Ω] [Fintype E] [Fintype X] [DecidableEq X]
    {P : C → Plan Ω E X d} (R : RecorderRepairCost.Program P) (c : C) (ω : Ω) (x : Option X) :
    effect ((P c).trial ω) x * effect ((P c).trial ω) x = effect ((P c).trial ω) x := by
  have eq := effect_of_trialTrace ((P c).trial ω) (R.gate c ω) (R.read c ω) x (R.trialTrace c ω x)
  rw [eq]
  have herm : (GroupedRepair.projector (R.gate c ω) (R.read c ω) x)ᴴ =
      GroupedRepair.projector (R.gate c ω) (R.read c ω) x := by
    simp only [GroupedRepair.projector,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      OwfCommit.GroupedRepair.select_star,Matrix.mul_assoc]
  simpa only [herm] using OwfCommit.GroupedRepair.gram (R.gate c ω) (R.read c ω) x

private theorem effect_lift {X : Type} [Fintype X] {w : ℕ} (M : Layout d w)
    (J : Instrument X d) (x : X) :
    effect (HeavyWorkspaceSender.instrument M J) x = M.extend M (effect J x) := by
  change (∑ k : Fin (J.rank x), (M.extend M (J.kraus x k))ᴴ * M.extend M (J.kraus x k)) = _
  simp only [Layout.extend_adj,← Layout.extend_mul,← Layout.extend_sum,effect]

/-- Tensoring with the identity on a retained bank cannot turn a
nonprojective word effect into a projective one. -/
theorem projective_of_lift {X : Type} [Fintype X] {w : ℕ} (M : Layout d w) (slot : Fin w)
    (J : Instrument X d) (x : X)
    (projective : effect (HeavyWorkspaceSender.instrument M J) x *
      effect (HeavyWorkspaceSender.instrument M J) x = effect (HeavyWorkspaceSender.instrument M J) x) :
    effect J x * effect J x = effect J x := by
  rw [effect_lift,← Layout.extend_mul] at projective
  ext i j : 1
  have entry := congrArg (fun K : Operator M.dim =>
    K (M.coordinates.symm (i,slot)) (M.coordinates.symm (j,slot))) projective
  simpa only [Layout.extend_entry,ite_true] using entry

private theorem effect_mix {X Y : Type} [Fintype X] [Fintype Y] (μ : PMF X)
    (J : X → Instrument Y d) (y : Y) :
    effect (InstrumentComposition.mix μ J) y = ∑ x, (μ x).toReal • effect (J x) y := by
  apply trace_separates
  intro ρ
  rw [← trace_effect,InstrumentComposition.mix_branch,Matrix.trace_sum,Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.smul_mul,Matrix.trace_smul,trace_effect]

/-- A genuine fresh classical coin gives a mixed quantum instrument,
even though each of its conditional reports is deterministic. -/
def bernoulli : Instrument (Option Unit) 1 :=
  InstrumentComposition.mix (PMF.uniformOfFintype Bool)
    (fun b => TrialDilation.halt (if b then some () else none) 1)

theorem bernoulli_effect :
    effect bernoulli (some ()) = (1/2 : ℝ) • (1 : Operator 1) := by
  rw [bernoulli,effect_mix,Fintype.sum_bool]
  norm_num [PMF.uniformOfFintype_apply,TrialDilation.effect_halt]

/-- The mixed Bernoulli instrument violates the same-space trial-trace
condition; it can only be represented projectively using extra space. -/
theorem bernoulli_nonprojective :
    effect bernoulli (some ()) * effect bernoulli (some ()) ≠ effect bernoulli (some ()) := by
  rw [bernoulli_effect,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  intro h
  have entry := congrArg (fun K : Operator 1 => K 0 0) h
  norm_num [Matrix.smul_apply,Complex.real_smul] at entry

theorem bernoulli_noProgram {C Ω E : Type} [Fintype Ω] [Fintype E]
    (P : C → Plan Ω E Unit 1) (c : C) (ω : Ω) (trial : (P c).trial ω = bernoulli) :
    IsEmpty (RecorderRepairCost.Program P) := by
  refine ⟨fun R => bernoulli_nonprojective ?_⟩
  simpa only [trial] using effect_projective R c ω (some ())

end Effects

section Transfer

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) {w : ℕ} (memory : Layout C.memory w) (opening : Layout C.output w) (blank : Fin w)
  (R : PublicStop.Rule) (n : ℕ) (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
  (L : InstrumentReflection.Implementation C) (sign : Bool) (positive : 1 ≤ n)
  (normal : (ProtocolGrid.schedule I.wire f).normal n = true)

local notation "C₊" => circuit C memory opening blank
local notation "L₊" => HeavyWorkspaceReflection.implementation C memory opening blank L

/-- Compare the unchanged physical plan's word law on the projected
posterior to the native trial. Exactly this agreement is needed after
lifting the physical plan, so it can be supplied only at a reached stop. -/
theorem trial_law_transfer (J : Instrument (Option (Bits (F.width n))) C.memory)
    (t : Transcript) (mask : Message) (c : C.Control) (ρ : State memory.dim) :
    Quantum.law (HeavyWorkspaceSender.instrument memory J) ρ =
      Quantum.law (PrivateRootTrial.instrument I f C₊ R n i normal L₊ sign positive t mask c) ρ ↔
    Quantum.law J (memory.reducedState ρ) =
      Quantum.law (PrivateRootTrial.instrument I f C R n i normal L sign positive t mask c)
        (memory.reducedState ρ) := by
  rw [HeavyWorkspaceContinuation.law_lift memory J ρ,
    HeavyReflectedMarginal.rootWord_law I f C memory opening blank R n i L sign positive normal t mask c ρ]

end Transfer

section Opening

open private OwfCommit.HeavyOperationalRecorder.anchor from OwfCommit.Recording.HeavySources.OperationalRecorder
open private OwfCommit.HeavyPublicRecorder.stopPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
  (L : InstrumentReflection.Implementation C) (sign : Bool) {Ω E : Type} [Fintype Ω] [Fintype E]

private abbrev Copy (I : Index F) (f : FunctionFamily d) (n : ℕ) :=
  Fin ((ProtocolGrid.schedule I.wire f).copies.count n)

variable (factory : Copy I f n → Transcript → Message → C.Control → Plan Ω E (Bits (F.width n)) C.memory)
  (blank : Fin C.memory) (accuracy b estimates ref : ℕ) (reference : Fin ref)
  (estimate : Copy I f n → Transcript → C.Control → Instrument (Option (Fin estimates)) C.memory)
  (repair : HeavyOperationalRecorder.SourceRepair I f C n normal L sign factory blank accuracy b estimates)

/-- The actual ordinary opening channel for the recorder that runs an
unchanged supplied physical root factory. -/
def operationalOpening :
    OpeningRepresentation.Map
      (HeavyOperationalRecorder.recorder I f C n normal L sign factory blank accuracy b estimates ref
        reference estimate repair).opening
      (NativeSenderOpening.test C (PublicTheorem.protocol I.wire f) n ((ExchangeGrammar.rule I.wire f).valid n)) :=
  let J := OwfCommit.HeavyOperationalRecorder.anchor I f C n normal L sign factory blank accuracy
  let slots := HeavyBankSize.capacity I f n (OwfCommit.HeavyPublicRecorder.stopPred I f n accuracy + 1)
  HeavyOpeningMap.native C (retainedLayout J slots ref) (Layout.product C.output (retainedCount J slots ref))
    (retainedBlank J slots ref reference) (PublicTheorem.protocol I.wire f) n ((ExchangeGrammar.rule I.wire f).valid n)

/-- Compose the partial-trace opening channel with the original sender's
opening-interface map. -/
def operationalToInterface {target : OpeningTest}
    (original : OpeningRepresentation.Map
      (NativeSenderOpening.test C (PublicTheorem.protocol I.wire f) n ((ExchangeGrammar.rule I.wire f).valid n)) target) :
    OpeningRepresentation.Map
      (HeavyOperationalRecorder.recorder I f C n normal L sign factory blank accuracy b estimates ref
        reference estimate repair).opening target :=
  HeavyOpeningMap.compose
    (operationalOpening I f C n normal L sign factory blank accuracy b estimates ref reference estimate repair) original

end Opening

end
end OwfCommit.HeavyRootCompatibility
