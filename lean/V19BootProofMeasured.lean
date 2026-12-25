import V19BootProofMeasure

/-! Relabel the fine instrument in the larger environment. Outcomes outside
the retained path labels have zero branch matrix. The resulting equality
is of distributions on both reports and the actual conditional state. -/
namespace OwfCommit.V19BootProofMeasured

open ClassicalInteraction Matrix ProverInstruments V19FiniteGateSet
open V19AdaptivePath (Tree)
open V19PathProofTree (traces)
open V19BootProofScript (Script History label probe)
open V19HeavyParentInstrument (keepDependent keepDependent_branch measured_keepDependent)
open V19RecorderInstrument (measured)
open V19SourceInstrument (measured_sample)
open InstrumentComposition (sample sample_branch)
open V19MeasuredGateError (kraus)
open V19SharedOpening (Word)
open scoped Classical Kronecker
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
noncomputable section

open SourceStopExecution V19RecorderInstrument RecorderInstrument RecorderMarginals
open V19SourceInstrument (measured_readout_of_injective readout_embedding_branch)
open V19BootProofMeasure (trace probe_branch)
open SourceRootReadout (branchOperator unitReference_branch)
open private OwfCommit.V19SourceInstrument.measured_eq_map_of_weighted
    OwfCommit.V19SourceInstrument.unitReference_injective from V19SourceInstrument

variable {d k : ℕ} {X : Type}

theorem agree {Ω : Type} [Fintype Ω] (I J : Instrument Ω d)
    (same : ∀ i (ρ : JointOperator d 1), I.branch i ρ = J.branch i ρ) (σ : State d) :
    measured I σ = measured J σ := by
  have weight (i : Ω) :
      (Quantum.law J σ i).toReal • (Quantum.posterior J σ i).density = branchOperator I i σ.density := by
    rw [Quantum.posterior_weight]
    change branchOperator J i σ.density = _
    apply OwfCommit.V19SourceInstrument.unitReference_injective
    rw [← unitReference_branch,← unitReference_branch,same]
  exact OwfCommit.V19SourceInstrument.measured_eq_map_of_weighted _ _ _ _ weight

theorem record (A : Script d k X) (t : ℕ) (h : History k)
    (W : Word d d) (out : Fin (2^W.env) → X)
    (addr : (traces A.plan t h).Path ↪ Fin (2^W.env))
    (yes : ∀ p, kraus d (2^W.env) W.columns (addr p) = (traces A.plan t h).product p)
    (no : ∀ i, i ∉ Set.range addr → kraus d (2^W.env) W.columns i = 0)
    (reply : ∀ p, out (addr p) = A.value ((traces A.plan t h).outcome p))
    (σ : State d) :
    (measured (probe W) σ).map (fun z => (out z.1,z.2)) = A.runAt t h σ := by
  obtain ⟨I,branch,ok⟩ := trace A t h
  have same (i : Fin (2^W.env)) (ρ : JointOperator d 1) :
      (probe W).branch i ρ = (readout I addr).branch i ρ := by
    by_cases image : i ∈ Set.range addr
    · obtain ⟨p,rfl⟩ := image
      rw [readout_embedding_branch I _ addr.injective,branch,probe_branch,yes]
    · have different (p) : addr p ≠ i := fun eq => image ⟨p,eq⟩
      rw [readout_branch,probe_branch,no i image]
      simp [different]
  rw [agree _ _ same,measured_readout_of_injective I addr addr.injective,PMF.map_comp,← ok]
  apply congrArg (PMF.map · _)
  funext p
  simp only [Function.comp_apply,reply]

end
end OwfCommit.V19BootProofMeasured
