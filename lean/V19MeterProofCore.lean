import V19RootEstimatorSector
import V19GaugeProofInstall
import V19GaugeProofNative
import V19GaugeProofRelation

/-! The source meter on the small memory implements the installed meter
on a retained sender, for arbitrary incoming states of the spectator bank. -/
namespace OwfCommit.V19RecordProofSource

open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open V19PublicKey V19HeavyWorkspaceSender V19RetainedWorkspace V19HeavyHistoryWorkspace
open V19HeavySourceEstimate (estimator)
open V19HeavySourceEstimate.Native (sourceGuessEffect)
open V19GaugeProof (Same)
open V19GaugeProof.Bank (up Factors)
open V19MotionProof (ipull Exact)
open V19FlowProofPlan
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
  (C : Circuit) (n : ℕ) (normal : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool)
  {X : Type} [Fintype X] (J : Instrument X C.memory) (slots ref : ℕ) (reference : Fin ref)
  (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) (t : Transcript) (ctrl : C.Control)
  (D : V19PhysicalReadout.Dilation C.memory)
  (equal : D.initᴴ * D.accept * D.init = sourceGuessEffect I f C n normal
    (V19HeavyInstalledEstimate.component I f n i) i sign t ctrl)

local notation "M" => retainedLayout J slots ref
local notation "C₁" => V19HeavyWorkspaceSender.retainedCircuit C J slots ref reference
local notation "H₀" => V19GaugeProof.sourceDilation I f C₁ n normal sign i t ctrl

include equal in
theorem sector_compression :
    (H₀).initᴴ * (H₀).accept * (H₀).init = up M (D.initᴴ * D.accept * D.init) :=
  (V19RootEstimatorSector.compression I f C n normal sign J slots ref reference i t ctrl).trans
    (congrArg (fun A => up M A) equal.symm)

include equal in
theorem sector_factors (pairs : ℕ) :
    Factors M (estimator D pairs)
      (V19HeavyInstalledEstimate.estimateAt I f C₁ n normal sign pairs i t ctrl) :=
  V19RestoreProofSpectator.factors M D H₀
    (sector_compression I f C n normal sign J slots ref reference i t ctrl D equal) pairs

end
end OwfCommit.V19RecordProofSource
