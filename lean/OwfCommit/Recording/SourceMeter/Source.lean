import OwfCommit.Recording.Controller.Cut
import OwfCommit.Recording.SourceMeter.Core
import OwfCommit.Recording.ResponseSampler.Label
import OwfCommit.Recording.TrialSubspace.Bank

/-! Source estimation and the local slot use only bare-sender columns.
The stored root bank is transported by the observable factor relation. -/
namespace OwfCommit.RecorderControllerSource

open TrialSubspace (Same)
open TrialSubspace.Bank (Factors label active)
open HeavySourceEstimate (estimator)
open HeavySourceEstimate.Native (sourceGuessEffect)
open ResponseSamplerLabel (Reading Seed)
open TrialSubspace (Valid Components)
open RepairOperation (localDim)
open RecorderControllerNative (slice trial slot)
open Matrix ClassicalInteraction RetainedWorkspace HeavyHistoryWorkspace
open ProverInstruments NativeSenderOpening HeavyWorkspaceSender
open MeasuredProgramPlan ResponseSamplerLink RecorderControllerLink
open PublicHashKey RecorderControllerErase RecorderControllerDriver RecorderControllerSetup
open HeavyParentInstrument ResponseSamplerDriver
open RepairOperation (Exact localPull ipull)
open TrialSubspace (Run)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 320000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

section Repair

open TrialSubspace.Bank (up slotRepair)
open TrialSubspace (source duration source_exact)
variable {d w p k : ℕ} {L : Layout d w} {X Y Z : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  {J : Instrument X d} {K : Instrument X L.dim}
  {E : Instrument Y d} {M : Instrument Y L.dim}

theorem slot_exact (trialLaw : Factors L J K) (estimateLaw : Factors L E M)
    (read : Option X → Z) (test : Y → Bool) (fuel : ℕ)
    (e : Fin d ↪ Fin p) (a₁ : Fin (localDim J) ↪ Fin p)
    (a₂ : Fin (localDim (active J E)) ↪ Fin p) (C : Components Z p k)
    (ok : Valid J (active J E) (label J read) test e a₁ a₂ C) (B : Bool → Operator p) :
    up L ((eval (source C fuel).plan (duration fuel) [] B).submatrix e e) =
      localPull K (label K read) (slotRepair K M read test fuel)
        (fun y => up L ((B y).submatrix e e)) :=
  trialLaw.local_exact estimateLaw read test fuel e _
    (source_exact J (active J E) (label J read) test e a₁ a₂ C ok fuel) B

end Repair

open private OwfCommit.HeavyPublicRecorder.trialPred from OwfCommit.Recording.HeavySources.PublicRecorder

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {a : ℕ}
  (G : RootScheduledSetup.Parameters I f n h sign a) (b : ℕ)

local notation "W" => (OwfCommit.HeavyPublicRecorder.trialPred I f n a + 1)
local notation "Q" => installed G b
local notation "X" => (((G.setup b).input b).native)

variable {p k l : ℕ}
variable (e : Fin G.circuit.memory ↪ Fin (2^p))
local notation "enc" => RecorderControllerSetup.inner G (slice e)

local notation "Bank" => retainedLayout (G.trial none) W G.rootRef
local notation "pairs" => UniformEstimateCutoff.pairs (G.precision b)
local notation "Observed" => HeavyFreshTrial.Opened I f n

variable (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (u : G.circuit.Control)
local notation "K" => trial G b i t u

attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  RepairOperation.ipull RepairOperation.localPull TrialSubspace.Bank.Factors

variable (D : PhysicalReadout.Dilation G.circuit.memory)
    (equal : D.initᴴ * D.accept * D.init = sourceGuessEffect I f G.circuit n h
      (HeavyInstalledEstimate.component I f n i) i sign t u)

attribute [local irreducible] HeavyInstalledEstimate.estimateAt
  HeavySourceEstimate.estimator UniformEstimateCutoff.pairs
  HeavySourceEstimate.Native.sourceGuessEffect

include equal in
theorem factors : Factors Bank (estimator D pairs) ((X).estimate i t u) := by
  have h₀ := sector_factors I f G.circuit n h sign (G.trial none) W G.rootRef
    G.rootReference i t u D equal pairs
  exact h₀

include equal in
theorem estimate (A : Run (Option (Fin (2*(pairs+1)+1))) (2^p) k l)
    (ok : Exact e A.plan l (estimator D pairs)) (B : Option (Fin (2*(pairs+1)+1)) → Operator (2^p)) :
    enc (eval A.plan l [] B) = ipull ((X).estimate i t u) (fun y => enc (B y)) :=
  exact_factors (factors G b i t u D equal) e A.plan ok B

attribute [local irreducible] UniformEstimateRepair.repair
  UniformEstimateRepair.damage HeavyWorkspaceSender.instrument

include equal in
theorem operation (J : Instrument Observed G.circuit.memory)
    (I₀ : Instrument (Option (Fin (2*(pairs+1)+1))) G.circuit.memory)
    (hj : Factors Bank J K) (hi : Same I₀ (estimator D pairs))
    (y : Fin (2*(pairs+1)+1)) (z : Fin (Q).padded) (g : Seed (d n) b)
    (a₁ : Fin (localDim J) ↪ Fin (2^p)) (a₂ : Fin (localDim (active J I₀)) ↪ Fin (2^p))
    (C : Components (Reading n b) (2^p) k)
    (ok : Valid J (active J I₀) (label J (ResponseSamplerLabel.read I f n b z g))
      (TrialSubspace.sourceAccept pairs (G.precision b) y) e a₁ a₂ C)
    (B : Bool → Operator (2^p)) :
    enc (eval (TrialSubspace.source C (G.precision b)).plan
      (TrialSubspace.duration (G.precision b)) [] B) =
        localPull K ((slot G b i t u).read z g) ((X).repair i t u y z g) (fun q => enc (B q)) := by
  have ef := same_factors (factors G b i t u D equal) hi
  exact slot_exact hj ef (ResponseSamplerLabel.read I f n b z g)
    (TrialSubspace.sourceAccept pairs (G.precision b) y) (G.precision b) e a₁ a₂ C ok B

end
end OwfCommit.RecorderControllerSource
