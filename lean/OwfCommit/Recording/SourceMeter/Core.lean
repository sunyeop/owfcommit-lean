import OwfCommit.Recording.Roots.RootEstimatorSector
import OwfCommit.Recording.TrialSubspace.Install
import OwfCommit.Recording.TrialSubspace.Native
import OwfCommit.Recording.TrialSubspace.Relation

/-! The source meter on the small memory implements the installed meter
on a retained sender, for arbitrary incoming states of the spectator bank. -/
namespace OwfCommit.RecorderControllerSource

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open PublicHashKey HeavyWorkspaceSender RetainedWorkspace HeavyHistoryWorkspace
open HeavySourceEstimate (estimator)
open HeavySourceEstimate.Native (sourceGuessEffect)
open TrialSubspace (Same)
open TrialSubspace.Bank (up Factors)
open RepairOperation (ipull Exact)
open MeasuredProgramPlan
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

section Transfer

variable {d w m k s : ℕ} {L : Layout d w} {Y : Type} [Fintype Y]
    {J E : Instrument Y d} {K : Instrument Y L.dim}

theorem same_factors (h : Factors L E K) (e : Same J E) : Factors L J K :=
  fun B => (h B).trans (congrArg (fun A => up L A) (e B).symm)

theorem exact_factors (h : Factors L J K) (e : Fin d ↪ Fin m)
    (P : Plan Y m k) (ok : Exact e P s J) (B : Y → Operator m) :
    up L ((eval P s [] B).submatrix e e) =
      ipull K (fun y => up L ((B y).submatrix e e)) :=
  (congrArg (fun A => up L A) (ok B)).trans (h (fun y => (B y).submatrix e e)).symm

end Transfer

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (n : ℕ) (normal : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool)
  {X : Type} [Fintype X] (J : Instrument X C.memory) (slots ref : ℕ) (reference : Fin ref)
  (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript) (ctrl : C.Control)
  (D : PhysicalReadout.Dilation C.memory)
  (equal : D.initᴴ * D.accept * D.init = sourceGuessEffect I f C n normal
    (HeavyInstalledEstimate.component I f n i) i sign t ctrl)

local notation "M" => retainedLayout J slots ref
local notation "C₁" => HeavyWorkspaceSender.retainedCircuit C J slots ref reference
local notation "H₀" => TrialSubspace.sourceDilation I f C₁ n normal sign i t ctrl

include equal in
theorem sector_compression :
    (H₀).initᴴ * (H₀).accept * (H₀).init = up M (D.initᴴ * D.accept * D.init) :=
  (RootEstimatorSector.compression I f C n normal sign J slots ref reference i t ctrl).trans
    (congrArg (fun A => up M A) equal.symm)

include equal in
theorem sector_factors (pairs : ℕ) :
    Factors M (estimator D pairs)
      (HeavyInstalledEstimate.estimateAt I f C₁ n normal sign pairs i t ctrl) :=
  StateRecoverySpectator.factors M D H₀
    (sector_compression I f C n normal sign J slots ref reference i t ctrl D equal) pairs

end
end OwfCommit.RecorderControllerSource
