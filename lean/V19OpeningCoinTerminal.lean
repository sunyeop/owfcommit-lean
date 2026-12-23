import V19OpeningReached
import V19NPStreamFailure

/-! Measured Hadamards implement the random tapes before and after the
selected edge, keeping the prover's register. The terminal operation
retains the full opening density and has explicit failure maps. -/
namespace OwfCommit.V19OpeningCoinTerminal

open ClassicalInteraction ArgumentReduction RelationExecution Matrix ProverInstruments GraphInteraction
open HamiltonianProtocol NativeSenderOpening V19HeavyParentInstrument V19NPOpeningAttack V19NPResidualInstrument
open V19NPStreamSource V19NPStreamDensity
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Controller

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)

local notation "slotOf" => V19NPStreamMixture.selectedSlot

/-- The earlier commitments and the external selected transcript remain
in the same frame. New receiver tapes are measured for the later edges. -/
def suffix {d : ℕ} (f : Frame (U.Control A n)) (t : Transcript) :
    Program (Option (Commitments f.graph.vertices × U.Control A n)) d :=
  V19OpeningCoinExecution.edges (U.circuits A P n f.statement f.graph d) P n f.repetition
    f.remaining (Function.update f.earlier f.edge t) f.control

theorem suffix_run {d : ℕ} (f : Frame (U.Control A n)) (t : Transcript) (ρ : State d) :
    (suffix U A P n f t).run ρ = (V19NPStreamWire.suffix U A P n f t).run ρ :=
  V19OpeningCoinExecution.edges_run ..

variable {m : ℕ} (S : OpeningTest) (last : Fin m → V19NPStreamDensity.Final (U.Control A n) S.dim)

/-- Dispatch to the original opening after the physically sampled graph
suffix. An empty frame or missing slot has only failure mass. -/
def controller {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) : Preparation d S.dim :=
  o.elim (V19NPAdaptiveFinish.reject d S.dim) fun f =>
    if h : slotOf f < m then
      V19NPStreamTerminal.compose (suffix U A P n f t)
        (fun (rows,c) => last ⟨slotOf f,h⟩ f.statement f.graph f.repetition rows c d)
    else V19NPAdaptiveFinish.reject d S.dim

/-- Compare whole matrices at the actual input density, including all
off-diagonal entries, by the joint report and posterior law. -/
theorem controller_apply {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) (ρ : State d) :
    (controller U A P n S last t o).apply ρ.density =
      (V19NPSlotFinish.controller U A P n S last t o).apply ρ.density := by
  rcases o with _ | f
  · rfl
  · by_cases slot : slotOf f < m
    · simp only [controller,V19NPSlotFinish.controller,Option.elim_some,dite_eq_left slot,V19NPStreamDensity.finish]
      rw [V19NPStreamTerminal.compose_law,V19NPStreamTerminal.compose_law,suffix_run]
    · simp only [controller,V19NPSlotFinish.controller,Option.elim_some,dite_eq_right slot]

theorem controller_restrict_apply {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) (ρ : State d)
    (keep : Fin S.dim → Prop) [DecidablePred keep] :
    ((controller U A P n S last t o).restrict keep).apply ρ.density =
      ((V19NPSlotFinish.controller U A P n S last t o).restrict keep).apply ρ.density := by
  ext i j : 1
  simp only [Preparation.restrict_entry,controller_apply]

variable (lastFailure : ∀ s x G j rows c d, Failure (last s x G j rows c d))

/-- The failure instrument is built from the actual measured suffix, its
abort outcomes, and the selected terminal failure map. -/
def controllerFailure {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) :
    Failure (@controller R U A P n m S last d t o) := by
  cases o with
  | none => exact V19NPStreamFailure.abort d S.dim
  | some f =>
    by_cases slot : slotOf f < m
    · simp only [controller,Option.elim_some,dite_eq_left slot]
      exact V19NPStreamFailure.composeFailure (suffix U A P n f t)
        (fun (rows,c) => last ⟨slotOf f,slot⟩ f.statement f.graph f.repetition rows c d)
        (fun (rows,c) => lastFailure ⟨slotOf f,slot⟩ f.statement f.graph f.repetition rows c d)
    · simp only [controller,Option.elim_some,dite_eq_right slot]
      exact V19NPStreamFailure.abort d S.dim

def guardedFailure {d : ℕ} (t : Transcript) (o : Option (Frame (U.Control A n))) :
    Failure ((@controller R U A P n m S last d t o).restrict (fun i => S.transcript i = t)) :=
  V19NPStreamFailure.guardFailure (controllerFailure U A P n S last lastFailure t o) (fun i => S.transcript i = t)

end Controller

section Score

open private OwfCommit.V19NPOpeningAttack.installed_score OwfCommit.V19NPOpeningAttack.branchMask
  from V19NPOpeningAttack

/-- For a common commit process, agreement of the prepared opening
density at every terminal input implies agreement in both experiments. -/
theorem install_score_of_density (C : Circuit) (S : OpeningTest)
    (left right : Transcript → C.Control → Preparation C.memory S.dim)
    (same : ∀ t c (ρ : State C.memory), (left t c).apply ρ.density = (right t c).apply ρ.density)
    (P : BitProtocol) (n : ℕ) (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (install C S left) P n live) P n b =
      OpeningMixture.score (test (install C S right) P n live) P n b := by
  rw [OwfCommit.V19NPOpeningAttack.installed_score,OwfCommit.V19NPOpeningAttack.installed_score]
  apply congrArg (V19MarkedMass.mean (run C P n live) (index C P n live))
  funext o
  rcases o with _ | p
  · rfl
  · simp only [OwfCommit.V19NPOpeningAttack.branchMask,Option.elim_some,branchDensity,same]

variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  {m : ℕ} (S : OpeningTest) (last : Fin m → Final (U.Control A n) S.dim)
  (lastFailure : ∀ s x G j rows c d, Failure (last s x G j rows c d))

local notation "physical" => V19OpeningReached.measuredCommit U D A P n gens lengths
local notation "native" => V19NPStreamWire.uniformCircuit U D A P n gens lengths
local notation "finish" => fun t o => (controller U A P n S last t o).restrict (fun i => S.transcript i = t)
local notation "nativeFinish" => fun t o => (V19NPSlotFinish.controller U A P n S last t o).restrict (fun i => S.transcript i = t)

/-- Both parts of the opening sender use measured fair coins. The guard
and failure maps are installed on the same surviving register. -/
def installed : Circuit := V19NPStreamFailure.installFailure physical S finish (guardedFailure U A P n S last lastFailure)

theorem installed_score (live : Transcript → Bool) (b : Bool) :
    OpeningMixture.score (test (installed U D A P n gens lengths S last lastFailure) P n live) P n b =
      OpeningMixture.score (test (install native S nativeFinish) P n live) P n b := by
  calc
    _ = OpeningMixture.score (test (install physical S finish) P n live) P n b :=
      V19NPStreamFailure.installed_score physical S finish (guardedFailure U A P n S last lastFailure) P n live b
    _ = OpeningMixture.score (test (install physical S nativeFinish) P n live) P n b :=
      install_score_of_density physical S finish nativeFinish
        (fun t c ρ => controller_restrict_apply U A P n S last t c ρ _) P n live b
    _ = _ := V19OpeningReached.measuredBoot_score U D A P n gens lengths S nativeFinish live b

end Score

section V19

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (U : Family R) (A : U.Program) (n : ℕ) (T : V19NPRowRegister.Register (U.Control A n))
  (D : WitnessPreservingReduction K R) (gens : U.Program → ℕ → V19NPGenerator.Generator R)
  (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)
  (key : V19Grid.KeyWire F) (f : FunctionFamily d)

local notation "P" => V19PublicTheorem.protocol key f
local notation "family" => V19NPGenerator.install U gens
local notation "count" => V19NPGenerator.slots U gens D lengths A n
local notation "labels" => V19NPRegisteredOpening.shared family A P n T count
local notation "last" => V19NPRegisteredOpening.terminal (m := count) family A P n T
local notation "live" => V19UniformPublicStop.live key f P n

def circuit : Circuit := installed U D A P n gens lengths labels last (V19NPStreamFailure.terminalFailure family A P n T)

theorem circuit_score (b : Bool) :
    OpeningMixture.score (test (circuit U A n T D gens lengths key f) P n live) P n b =
      OpeningMixture.score (test (V19NPStreamFailure.circuit U A n T D gens lengths key f) P n live) P n b := by
  have same : OpeningMixture.score (test (circuit U A n T D gens lengths key f) P n live) P n b =
      OpeningMixture.score (test (V19NPRegisteredOpening.circuit U A n T D gens lengths key f) P n live) P n b :=
    installed_score U D A P n gens lengths labels last (V19NPStreamFailure.terminalFailure family A P n T) live b
  exact same.trans (V19NPStreamFailure.circuit_score U A n T D gens lengths key f b).symm

theorem circuit_gap :
    (test (circuit U A n T D gens lengths key f) P n live).signedGap P n =
      (test (V19NPStreamFailure.circuit U A n T D gens lengths key f) P n live).signedGap P n := by
  change OpeningMixture.score _ P n false - OpeningMixture.score _ P n true = _
  rw [circuit_score U A n T D gens lengths key f false,circuit_score U A n T D gens lengths key f true]
  rfl

theorem circuit_streamGap (covers : V19NPRegisteredOpening.Covers U A n T D gens key f) :
    (test (circuit U A n T D gens lengths key f) P n live).signedGap P n =
      V19NPStreamReduction.expectedGap D U gens lengths key f A n := by
  rw [circuit_gap U A n T D gens lengths key f,V19NPStreamFailure.circuit_signedGap U A n T D gens lengths key f]
  exact V19NPRegisteredOpening.gap_eq U A n T D gens lengths key f covers

/-- The common output test uses the same projective readout after the
measured prefix and suffix. -/
def projectiveCircuit : Circuit :=
  { circuit U A n T D gens lengths key f with
    distinguish := fun _ _ =>
      ((V19NPLeafReadout.sharedPlan family A P n T count).pad (gens A n).memory).instrument }

theorem projectiveCircuit_eq : projectiveCircuit U A n T D gens lengths key f = circuit U A n T D gens lengths key f := by
  let C := circuit U A n T D gens lengths key f
  have readout : (fun (_ : Transcript) (_ : C.Control) =>
      ((V19NPLeafReadout.sharedPlan family A P n T count).pad (gens A n).memory).instrument) = C.distinguish := by
    funext t c
    exact (V19NPLeafReadout.registered_readout U A n T D gens lengths key f t c).symm
  change { C with distinguish := _ } = C
  rw [readout]

end V19

end
end OwfCommit.V19OpeningCoinTerminal
