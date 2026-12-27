import OwfCommit.Extraction.BranchCircuits.Budget
import OwfCommit.Extraction.BranchCircuits.Window
import OwfCommit.Extraction.JobIntervals.Endpoint

/-! A public slot budget and row clock for each normal input.
The budget works simultaneously for all choices of copy and site. -/
namespace OwfCommit.BranchCircuitSchedule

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

include W in
theorem dimensions (input : Fits r u) (N : Num r u n) : Num r u M ∧ Num r u L :=
  ⟨SourceTag.pivots_code input N (WordAlgorithmWidth.invoke W input N),
    HonestImplementationCompute.out input N (number input 0)⟩

include W in
theorem accuracy (input : Fits r u) (N : Num r u n) :
    Accuracy r u Z₀ R₀ := by
  obtain ⟨m,w⟩ := dimensions W input N
  have one := number input 1
  refine ⟨number input _,times input (number input _) (plus input w m),?_,
    fun _ => precision_pos _ _ _⟩
  exact times input (times input (number input 8) (plus input m one))
    (power input (plus input N one) t)

theorem reserve (input : Fits r u) (N : Num r u n) (Z : Poly r z) :
    ∃ a l : ℕ, ∀ x (i : Fin ((sched).copies.count (n x))) (site : Fin (sitesAt I f (n x))) slot,
      a * (r x + 1)^l ≤ slot →
        Enough hf C W P A (n x) slot (selected I f (n x) i site)
          (Z₀ x) (R₀ x) (M x) (L x) (z x) := by
  have G := HonestImplementationPrograms.build f C W input N
  obtain ⟨m,w⟩ := dimensions W input N
  have O := times input G.count G.span
  have offset := plus input O (times input (SourceJobEndpoint.sites C W f input N)
    (times input (number input 2) m))
  have R := accuracy W cfg t h input N
  obtain ⟨a,l,H⟩ := BranchCircuitBudget.reserve (coin := Z₀) hf C W P A
    (size input N) (size input m) (size input w) Z (size input offset)
    (size input R.total) (size input R.inverse) R.positive
  refine ⟨a,l,?_⟩
  intro x i site slot large
  exact H x _ slot (Nat.add_le_add (Nat.mul_le_mul_right _ i.isLt.le)
    (Nat.mul_le_mul_right _ site.isLt.le)) large

variable (cut : ∀ x, Fin (pivots (n x) (d (n x)) + 1))

include W in
theorem clock (input : Fits r u) (N : Num r u n)
    (Cut : Num r u (fun x => (cut x).val)) :
    Num r u (fun x => ticks (M x) (cut x).val) :=
  BranchCircuitWindow.clock (m := M) cut input (dimensions W input N).1 Cut

variable {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1)}
    {site : ∀ x, Fin (sitesAt I f (n x))}
    {q : X → Point} {y : ∀ x, Bits (labelWidth (n x) (d (n x)))}

local notation "offset" => (fun i => selected I f (n i)
  (componentCopies sched (n i) (c i) (j i)) (site i))

theorem serves (emit : Generates hf C W P A)
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Site : Num r u (fun x => (site x).val)) (Cut : Num r u (fun x => (cut x).val))
    (Q : Computes r u (fun x => point (q x))) (Y : Computes r u (fun x => List.ofFn (y x))) :
    Serves r u (fun i => query hf C W P A (n i) (k i) (offset i) (Z₀ i) (R₀ i)
      (M i) (L i) (cut i) (q i) (y i)) (fun i => ticks (M i) (cut i).val)
      (fun _ => encode payload) := by
  have J := TargetReductionSelect.component f C W (c := c) (j := j) input N D B
  have O := SourceJobEndpoint.offset C W (i := fun x => componentCopies sched (n x) (c x) (j x))
    (site := site) input N J Site
  obtain ⟨m,w⟩ := dimensions W input N
  exact BranchCircuitWindow.serves hf C W P A emit (m := M) (w := L) (off := offset) cut (q := q) (y := y)
    input N K O m w Cut (accuracy W cfg t h input N) Q Y

theorem padded (emit : Generates hf C W P A) {left right : X → ℕ}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Site : Num r u (fun x => (site x).val)) (Cut : Num r u (fun x => (cut x).val))
    (Q : Computes r u (fun x => point (q x))) (Y : Computes r u (fun x => List.ofFn (y x)))
    (J : Num r u left) (G : Num r u right) :
    Serves r u (fun i => MeasuredProgramExtend.extend (left i) (right i)
      (query hf C W P A (n i) (k i) (offset i) (Z₀ i) (R₀ i)
        (M i) (L i) (cut i) (q i) (y i))) (fun i => ticks (M i) (cut i).val)
      (fun _ => encode payload) :=
  MeasuredProgramExtend.serves (SenderCircuitUniform.sizes A input N).1 J G
    (serves hf C W P A cfg t h cut (c := c) (j := j) (site := site) (q := q) (y := y)
      emit input N K D B Site Cut Q Y)

end
end OwfCommit.BranchCircuitSchedule
