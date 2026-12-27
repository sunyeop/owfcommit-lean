import OwfCommit.Extraction.QueryPrefix.Core
import OwfCommit.Extraction.QueryPrefix.Plan
import OwfCommit.Extraction.QuerySuffix.Pad

/-! The pre-selection interval uses the common padded memory and clock
for every site. Neither the physical law nor the command budget needs a
length assumption on the initial transcript or classical control. -/
namespace OwfCommit.QueryPrefix

open ClassicalInteraction PublicHashKey
open SenderMachine (Program width)
open HonestSuffixCode (Point point)
open RecorderControllerSetup (rel installed)
open RecorderControllerConcrete (parameters)
open RecorderControllerPadded (embed)
open RecorderControllerNative (slice)
open ResponseSamplerLink (Live)
open SelectedSourceIH (copyStart jobs)
open ProtectedMiss (sitesAt)
open ThresholdParameters (output)
open TreeSourceExtraction (pivots)
open CHVPrefixExecution (Pick)
open MarkedDecomposition (componentCopies)
open ResponseSamplerOption (encode)
open ResponseSamplerData (Serves)
open WordAlgorithmCalc
open StackProgramCode (Word)
open TargetReductionSchedule (Num)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2900
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section Physical
variable (A : Program) (I : Index F) (f : FunctionFamily d)
  (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true)
  (sign : Bool) (a : ℕ) (P : BitProtocol) (b k left right : ℕ)

local notation "G" => parameters I f n h sign a P A
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "C₀" => (installed G b).circuit
local notation "X" => (((G).setup b).input b).native
local notation "e" => embed I f n h sign a P A left right

theorem live (i : Fin ((S).copies.count n)) (site : Fin (sitesAt I f n)) (q : Point)
    (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k) :
    let R := rel G b (slice e) (copyStart I.wire f n i)
    Live R R id (pre A I f n k left right i site q) (ticks I f n)
      (HeavyParentInstrument.jobs (C := C₀) (ExchangeGrammar.rule I.wire f) n
        ((jobs I.wire f n h i).take site.val) (copyStart I.wire f n i) (some q)) :=
  QuerySuffixPad.pad_live (p := width A n) left right (QuerySuffixSize.pre_le I f n site)
    (raw_live A I f n h sign a P b k i site q bound cap)

theorem jobsAt (c : Fin ((S).componentsPred n+1)) (j : Fin ((S).repetitionsPred n+1))
    (p : Pick X) (q : Point)
    (bound : A.gates.fuel n ≤ k) (cap : output n 0 + pivots n (d n) ≤ k) :
    let i := componentCopies S n c j
    let R := rel G b (slice e) (copyStart I.wire f n i)
    Live R R id (pre A I f n k left right i p.site q) (ticks I f n)
      (RecorderConstructionChoice.jobsAt X c j p (some q)) :=
  QuerySuffixPad.pad_live (p := width A n) left right (QuerySuffixSize.pre_le I f n p.site)
    (raw_choice A I f n h sign a P b k q bound cap c j p)

end Physical

variable {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (A : Program)
    {X : Type} {r n k left right : X → ℕ} {u : X → Word}
    {i : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).copies.count (n x))}
    {site : ∀ x, Fin (sitesAt I f (n x))} {q : X → Point}
include hf C W

theorem serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (L : Num r u left) (R : Num r u right) (J : Num r u (fun x => (i x).val))
    (S : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x))) :
    Serves r u (fun x => pre A I f (n x) (k x) (left x) (right x) (i x) (site x) (q x))
      (fun x => ticks I f (n x)) (fun _ => encode point) :=
  QuerySuffixPad.pad_serves (SenderCircuitCode.initial A input N).1 L R K
    (SourceJobEndpoint.clocks C W input N S).1
    (fun x => QuerySuffixSize.pre_le I f (n x) (site x))
    (SourceJobEndpoint.pre_serves hf C W A input N K J S Q)

theorem serves_at {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1)}
    (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (L : Num r u left) (R : Num r u right)
    (C₀ : Num r u (fun x => (c x).val)) (J : Num r u (fun x => (j x).val))
    (S : Num r u (fun x => (site x).val)) (Q : Computes r u (fun x => point (q x))) :
    let idx := fun x => componentCopies (ProtocolGrid.schedule I.wire f) (n x) (c x) (j x)
    Serves r u (fun x => pre A I f (n x) (k x) (left x) (right x) (idx x) (site x) (q x))
      (fun x => ticks I f (n x)) (fun _ => encode point) :=
  serves hf C W A input N K L R (TargetReductionSelect.component f C W (c := c) (j := j)
    input N C₀ J) S Q

end
end OwfCommit.QueryPrefix
