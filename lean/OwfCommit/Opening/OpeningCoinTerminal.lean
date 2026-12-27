import OwfCommit.Opening.OpeningReached
import OwfCommit.Arguments.Provers.StreamFailure

/-! Measured Hadamards implement the random tapes before and after the
selected edge, keeping the prover's register. The terminal operation
retains the full opening density and has explicit failure maps. -/
namespace OwfCommit.OpeningCoinTerminal

open ClassicalInteraction ArgumentReduction RelationExecution Matrix ProverInstruments GraphInteraction
open HamiltonianProtocol NativeSenderOpening HeavyParentInstrument NPOpeningAttack NPResidualInstrument
open NPStreamSource NPStreamDensity
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Controller

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)

local notation "slotOf" => NPStreamMixture.selectedSlot

/-- The earlier commitments and the external selected transcript remain
in the same frame. New receiver tapes are measured for the later edges. -/
def suffix {d : ℕ} (f : Frame (U.Control A n)) (t : Transcript) :
    Program (Option (Commitments f.graph.vertices × U.Control A n)) d :=
  OpeningCoinExecution.edges (U.circuits A P n f.statement f.graph d) P n f.repetition
    f.remaining (Function.update f.earlier f.edge t) f.control

theorem suffix_run {d : ℕ} (f : Frame (U.Control A n)) (t : Transcript) (ρ : State d) :
    (suffix U A P n f t).run ρ = (NPStreamWire.suffix U A P n f t).run ρ :=
  OpeningCoinExecution.edges_run ..

variable {m : ℕ} (S : OpeningTest) (last : Fin m → NPStreamDensity.Final (U.Control A n) S.dim)

/-- Dispatch to the original opening after the physically sampled graph
suffix. An empty frame or missing slot has only failure mass. -/
def controller {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) : Preparation d S.dim :=
  o.elim (NPAdaptiveFinish.reject d S.dim) fun f =>
    if h : slotOf f < m then
      NPStreamTerminal.compose (suffix U A P n f t)
        (fun (rows,c) => last ⟨slotOf f,h⟩ f.statement f.graph f.repetition rows c d)
    else NPAdaptiveFinish.reject d S.dim

/-- Compare whole matrices at the actual input density, including all
off-diagonal entries, by the joint report and posterior law. -/
theorem controller_apply {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) (ρ : State d) :
    (controller U A P n S last t o).apply ρ.density =
      (NPSlotFinish.controller U A P n S last t o).apply ρ.density := by
  rcases o with _ | f
  · rfl
  · by_cases slot : slotOf f < m
    · simp only [controller,NPSlotFinish.controller,Option.elim_some,dite_eq_left slot,NPStreamDensity.finish]
      rw [NPStreamTerminal.compose_law,NPStreamTerminal.compose_law,suffix_run]
    · simp only [controller,NPSlotFinish.controller,Option.elim_some,dite_eq_right slot]

theorem controller_restrict_apply {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) (ρ : State d)
    (keep : Fin S.dim → Prop) [DecidablePred keep] :
    ((controller U A P n S last t o).restrict keep).apply ρ.density =
      ((NPSlotFinish.controller U A P n S last t o).restrict keep).apply ρ.density := by
  ext i j : 1
  simp only [Preparation.restrict_entry,controller_apply]

variable (lastFailure : ∀ s x G j rows c d, Failure (last s x G j rows c d))

/-- The failure instrument is built from the actual measured suffix, its
abort outcomes, and the selected terminal failure map. -/
def controllerFailure {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) :
    Failure (@controller R U A P n m S last d t o) := by
  cases o with
  | none => exact NPStreamFailure.abort d S.dim
  | some f =>
    by_cases slot : slotOf f < m
    · simp only [controller,Option.elim_some,dite_eq_left slot]
      exact NPStreamFailure.composeFailure (suffix U A P n f t)
        (fun (rows,c) => last ⟨slotOf f,slot⟩ f.statement f.graph f.repetition rows c d)
        (fun (rows,c) => lastFailure ⟨slotOf f,slot⟩ f.statement f.graph f.repetition rows c d)
    · simp only [controller,Option.elim_some,dite_eq_right slot]
      exact NPStreamFailure.abort d S.dim

def guardedFailure {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) :
    Failure ((@controller R U A P n m S last d t o).restrict (fun i => S.transcript i = t)) :=
  NPStreamFailure.guardFailure (controllerFailure U A P n S last lastFailure t o) (fun i => S.transcript i = t)

end Controller

section Score

open private OwfCommit.NPOpeningAttack.installed_score OwfCommit.NPOpeningAttack.branchMask
  from OwfCommit.Arguments.Provers.OpeningAttack

/-- For a common commit process, agreement of the prepared opening
density at every terminal input implies agreement in both experiments. -/
theorem install_score_of_density (C : Circuit) (S : OpeningTest)
    (left right : Transcript → C.Control → Preparation C.memory S.dim)
    (same : ∀ t c (ρ : State C.memory), (left t c).apply ρ.density = (right t c).apply ρ.density)
    (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (install C S left) P n live) P n b =
      OpeningMixture.score (test (install C S right) P n live) P n b := by
  rw [OwfCommit.NPOpeningAttack.installed_score,OwfCommit.NPOpeningAttack.installed_score]
  apply congrArg (MarkedMass.mean (run C P n live) (index C P n live))
  funext o
  rcases o with _ | p
  · rfl
  · simp only [OwfCommit.NPOpeningAttack.branchMask,Option.elim_some,branchDensity,same]

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  {m : ℕ} (S : OpeningTest) (last : Fin m → Final (U.Control A n) S.dim)
  (lastFailure : ∀ s x G j rows c d, Failure (last s x G j rows c d))

local notation "physical" => OpeningReached.measuredCommit U D A P n gens lengths
local notation "native" => NPStreamWire.uniformCircuit U D A P n gens lengths
local notation "finish" => fun t o => (controller U A P n S last t o).restrict (fun i => S.transcript i = t)
local notation "nativeFinish" => fun t o => (NPSlotFinish.controller U A P n S last t o).restrict (fun i => S.transcript i = t)

/-- Both parts of the opening sender use measured fair coins. The guard
and failure maps are installed on the same surviving register. -/
def installed : Circuit := NPStreamFailure.installFailure physical S finish (guardedFailure U A P n S last lastFailure)

theorem installed_score (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (installed U D A P n gens lengths S last lastFailure) P n live) P n b =
      OpeningMixture.score (test (install native S nativeFinish) P n live) P n b := by
  calc
    _ = OpeningMixture.score (test (install physical S finish) P n live) P n b :=
      NPStreamFailure.installed_score physical S finish (guardedFailure U A P n S last lastFailure) P n live b
    _ = OpeningMixture.score (test (install physical S nativeFinish) P n live) P n b :=
      install_score_of_density physical S finish nativeFinish
        (fun t c ρ => controller_restrict_apply U A P n S last t c ρ _) P n live b
    _ = _ := OpeningReached.measuredBoot_score U D A P n gens lengths S nativeFinish live b

end Score

section Protocol

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (U : Family R) (A : U.Program) (n : ℕ) (T : NPRowRegister.Register (U.Control A n))
  (D : WitnessPreservingReduction K R) (gens : U.Program → ℕ → NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)

local notation "P" => PublicTheorem.protocol key f
local notation "family" => NPGenerator.install U gens
local notation "count" => NPGenerator.slots U gens D lengths A n
local notation "labels" => NPRegisteredOpening.shared family A P n T count
local notation "last" => NPRegisteredOpening.terminal (m := count) family A P n T
local notation "live" => UniformPublicStop.live key f P n

def circuit : Circuit := installed U D A P n gens lengths labels last (NPStreamFailure.terminalFailure family A P n T)

theorem circuit_score (b : Bool) :
    OpeningMixture.score (test (circuit U A n T D gens lengths key f) P n live) P n b =
      OpeningMixture.score (test (NPStreamFailure.circuit U A n T D gens lengths key f) P n live) P n b := by
  have same : OpeningMixture.score (test (circuit U A n T D gens lengths key f) P n live) P n b =
      OpeningMixture.score (test (NPRegisteredOpening.circuit U A n T D gens lengths key f) P n live) P n b :=
    installed_score U D A P n gens lengths labels last (NPStreamFailure.terminalFailure family A P n T) live b
  exact same.trans (NPStreamFailure.circuit_score U A n T D gens lengths key f b).symm

theorem circuit_gap :
    (test (circuit U A n T D gens lengths key f) P n live).signedGap P n =
      (test (NPStreamFailure.circuit U A n T D gens lengths key f) P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [circuit_score U A n T D gens lengths key f false,circuit_score U A n T D gens lengths key f true]
  rfl

theorem circuit_streamGap (covers : NPRegisteredOpening.Covers U A n T D gens key f) :
    (test (circuit U A n T D gens lengths key f) P n live).signedGap P n =
      NPStreamReduction.expectedGap D U gens lengths key f A n := by
  rw [circuit_gap U A n T D gens lengths key f,NPStreamFailure.circuit_signedGap U A n T D gens lengths key f]
  exact NPRegisteredOpening.gap_eq U A n T D gens lengths key f covers

/-- The common output test uses the same projective readout after the
measured prefix and suffix. -/
def projectiveCircuit : Circuit :=
  { circuit U A n T D gens lengths key f with
    distinguish := fun _ _ =>
      ((NPLeafReadout.sharedPlan family A P n T count).pad (gens A n).memory).instrument }

theorem projectiveCircuit_eq : projectiveCircuit U A n T D gens lengths key f = circuit U A n T D gens lengths key f := by
  let C := circuit U A n T D gens lengths key f
  have readout : (fun (_ : Transcript) (_ : C.Control) =>
      ((NPLeafReadout.sharedPlan family A P n T count).pad (gens A n).memory).instrument) = C.distinguish := by
    funext t c
    exact (NPLeafReadout.registered_readout U A n T D gens lengths key f t c).symm
  change { C with distinguish := _ } = C
  rw [readout]

end Protocol

end
end OwfCommit.OpeningCoinTerminal
