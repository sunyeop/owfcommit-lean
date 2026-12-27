import OwfCommit.Extraction.BranchCircuits.Schedule
import OwfCommit.Circuits.RowSynthesis.Endpoint

/-! Uniform synthesis of the full padded query, using the concrete
pivot circuits and the honest continuation. -/
namespace OwfCommit.BranchCircuitEndpoint

open ClassicalInteraction
open MeasuredProgramPlan (Plan Bounded)
open RecorderConstructionBranch (Body)
open RecorderConstructionNode (Row History)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width memory observer)
open HonestSuffixCode (Point point payload)
open BranchCircuitData (Rows Reached)
open RowSynthesisCoin (Coin)
open RowSynthesisNative (Inputs Accuracy)
open PivotCircuitView (Fields)
open RowSynthesisPlan (plan bill)
open HonestSuffixCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open BranchCircuitNative (Enough ticks query)
open BranchCircuitWindow (Generates)
open TreeSourceExtraction (pivots labelWidth)
open RowSynthesisRows (coin)
open EffectBound (precision precision_pos)
open ProtectedMiss (sitesAt)
open SourceJobSource (selected)
open MarkedDecomposition (componentCopies)
open TargetReductionSchedule (Num)
open WordAlgorithmMul (power)

variable (cfg : CHVDiscreteCut.Parameters) (t : ℕ)
    {X : Type} {r n k z : X → ℕ} {u : X → Word}
    (h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)

local notation "sched" => ProtocolGrid.schedule I.wire f
local notation "M" => (fun x => pivots (n x) (d (n x)))
local notation "L" => (fun x => ThresholdParameters.output (n x) 0)
local notation "Z₀" => (fun x => coin cfg (h x))
local notation "R₀" => (fun x => precision (M x) (n x) t)

theorem generates : Generates hf C W P A := by
  intro X r u z c b k use y H R U Y K
  exact RowSynthesisEndpoint.serves hf C W P A (z := z) (c := c) (k := k)
    (use := use) (y := y) H R U Y K

variable (cut : ∀ x, Fin (pivots (n x) (d (n x)) + 1))

variable {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1)}
    {site : ∀ x, Fin (sitesAt I f (n x))}
    {q : X → Point} {y : ∀ x, Bits (labelWidth (n x) (d (n x)))}

local notation "offset" => (fun i => selected I f (n i)
  (componentCopies sched (n i) (c i) (j i)) (site i))

theorem serves {left right : X → ℕ}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Site : Num r u (fun x => (site x).val)) (Cut : Num r u (fun x => (cut x).val))
    (Q : Computes r u (fun x => point (q x))) (Y : Computes r u (fun x => List.ofFn (y x)))
    (J : Num r u left) (G : Num r u right) :
    Serves r u (fun i => MeasuredProgramExtend.extend (left i) (right i)
      (query hf C W P A (n i) (k i) (offset i) (Z₀ i) (R₀ i)
        (M i) (L i) (cut i) (q i) (y i))) (fun i => ticks (M i) (cut i).val)
      (fun _ => encode payload) :=
  BranchCircuitSchedule.padded hf C W P A cfg t h cut (c := c) (j := j) (site := site)
    (q := q) (y := y) (generates hf C W P A) input N K D B Site Cut Q Y J G

end
end OwfCommit.BranchCircuitEndpoint
