import OwfCommit.Circuits.Ancillas.SourceLaw
import OwfCommit.Circuits.Ancillas.SourceCost
import OwfCommit.Circuits.Frontier.Cost

/-!
# A statement generator with temporary qubits and a fixed graph prover

One device performs the joint preparation and subsequent interaction. It is
chosen before the commitment protocol and reduction. The source bound counts
its measurements and the device bound covers the entire installed strategy.
-/
namespace OwfCommit.CircuitFreshSource

open ArgumentReduction RelationExecution
open FrontierCircuit (Device)
open CircuitModel (Network family falseExperiment)
open ProtocolConstructionEndpoint (protocol)
open LengthNormalization (Secure)
open CircuitAdaptiveSource.Source (workspace)

noncomputable section
set_option maxHeartbeats 740000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

structure Prover (R : Relation) where
  source : Source
  falseOnly : source.FalseOnly R
  later : Device

variable {K : ReductionModel} {R : Relation}

def Prover.strategy (A : Prover R) := A.source.strategy A.falseOnly A.later.denote

def runs (R : Relation) : FalseRuns R :=
  (family (Prover.strategy (R := R))).machines.falseRuns WireSoundness.verifier

variable (D : WitnessPreservingReduction K R) (P : BitProtocol)

namespace Prover

variable (A : Prover R)

theorem compile : ∃ I : Device, A.source.Installed A.later.denote I.denote := by
  obtain ⟨M,H⟩ := A.source.install A.later.network
  refine ⟨Device.ofNetwork (Network.ofHardware M),?_⟩
  rw [Device.hardware,← A.later.network_eq]
  exact H

def device : Device := A.compile.choose

theorem installed : A.source.Installed A.later.denote A.device.denote := A.compile.choose_spec

theorem supported : A.source.FalseOnly R ↔ A.device.denote.FalseOnly R :=
  A.installed.false_iff R

def target : Device.FalseProver R := ⟨A.device,A.supported.mp A.falseOnly⟩

theorem same : A.target.strategy = A.strategy := A.installed.strategy A.falseOnly

theorem generated (n : ℕ) :
    A.target.strategy.generate n = (A.source.generate A.falseOnly n).law := by
  rw [A.same]
  rfl

/--
The installed prover samples exactly the source's joint distribution of
statements and private workspaces.
-/
theorem joint (n : ℕ) :
    ((A.target.strategy.generate n).map fun z => (z.statement,z.prover)) =
      A.source.joint n := by
  rw [A.generated n,A.source.generate_joint]

/-- Every installed sample has a positive original history with the same
statement and state and the original worst-case preparation bound. -/
theorem sample (n : ℕ) (z : FalseSample R) (hz : z ∈ (A.target.strategy.generate n).support) :
    ∃ i ∈ (A.source.law n).support, A.source.statement n i = z.statement ∧
      workspace (A.source.posterior n i) = z.prover ∧
      A.source.actual n (A.source.readout n i) ≤ A.source.time n := by
  rw [A.generated n] at hz
  exact A.source.sample_cost A.falseOnly n z hz

/--
Installing the source preserves the complete acceptance experiment for the
specified reduction and commitment protocol.
-/
theorem experiment :
    (runs R).experiment D P A = (Device.runs R).experiment D P A.target := by
  change falseExperiment D P A.strategy = _
  rw [Device.runs_eq,A.same]

theorem efficient {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    Device.ProverCost D (protocol hf) A.target ∧
      (runs R).experiment D (protocol hf) A =
        (Device.runs R).experiment D (protocol hf) A.target :=
  ⟨Device.prover_cost hf D A.target,A.experiment D _⟩

theorem physical {d : ℕ → ℕ} {f : FunctionFamily d} (hf : Secure f) :
    A.source.Cost ∧ Device.ProverCost D (protocol hf) A.target ∧
      (runs R).experiment D (protocol hf) A =
        (Device.runs R).experiment D (protocol hf) A.target :=
  ⟨A.source.cost,A.efficient D hf⟩

end Prover
end
end OwfCommit.CircuitFreshSource
