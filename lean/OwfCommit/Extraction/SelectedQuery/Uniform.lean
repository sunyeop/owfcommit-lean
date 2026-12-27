import OwfCommit.Extraction.SelectedQuery.Plan
import OwfCommit.Extraction.BranchCircuits.Endpoint
import OwfCommit.Recording.Construction.Wire

/-! Synthesize the prefix from any readable setup. A row query sees
the selected site and the starting coordinate through the codec of
the setup output, and carries the full saved choice forward. -/
namespace OwfCommit.SelectedQueryUniform

open ClassicalInteraction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width)
open HonestSuffixCode (Point point payload)
open RecorderControllerConcrete (parameters)
open RecorderControllerSetup (installed rel)
open RecorderControllerNative (slice)
open RecorderControllerPadded (embed)
open BranchCircuitNative (query ticks Enough)
open RecorderConstructionPrefix (Start Completed RowPlan beginRun readPrefix prefixPlan)
open RecorderConstructionSupport (Output)
open CHVPrefixExecution (Tape Pick Coord Schedule target)
open MeasuredProgramPlan (Plan Bounded)
open RowSynthesisRows (rows coin)
open EffectBound (runQueries precision precision_pos)
open TreeSourceExtraction (pivots labelWidth)
open MarkedDecomposition (componentCopies)
open SourceJobSource (selected)
open ProtectedMiss (sitesAt)
open MeasuredProgramExtend (extend)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open SelectedQueryPlan (current dim Setup branch run)
open StackProgramCode (Word)
open WordAlgorithmCalc
open TargetReductionSchedule (Num)
open ResponseSamplerData (Serves)
open ResponseSamplerOption (encode)
open RecorderConstructionConnect (saved)
open ChoiceCircuitCodec (save)

variable (sign : Bool) (cfg : CHVDiscreteCut.Parameters) (t : ℕ)
    {T : Type} {r n a b k left right s : T → ℕ} {u : T → Word}
    (h : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
    {c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1)}
    {j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1)}
    (cut : ∀ x, Fin (pivots (n x) (d (n x))+1))
    {U : ∀ x, Setup I f P A (n x) (h x) sign (a x) (b x) (k x) (left x) (right x)}
    {y : ∀ x, Bits (labelWidth (n x) (d (n x)))}

local notation "X" => (fun i => current I f P A (n i) (h i) sign (a i) (b i))
local notation "branches" => (fun i => branch hf C W P A (n i) (h i) sign (a i) (b i)
  (c i) (j i) cfg t (k i) (cut i) (left i) (right i) (y i))
local notation "plan" => (fun i => run hf C W P A (n i) (h i) sign (a i) (b i)
  (c i) (j i) cfg t (k i) (cut i) (left i) (right i) (U i) (s i) (y i))
local notation "time" => (fun i => ticks (pivots (n i) (d (n i))) (cut i).val)

include W in
theorem clock (input : Fits r u) (N : Num r u n)
    (Cut : Num r u (fun x => (cut x).val)) (S : Num r u s) :
    Num r u (fun x => s x + time x) :=
  WordAlgorithmJoin.plus input S (BranchCircuitSchedule.clock W cut input N Cut)

theorem serves (input : Fits r u) (N : Num r u n) (K : Num r u k)
    (D : Num r u (fun x => (c x).val)) (B : Num r u (fun x => (j x).val))
    (Cut : Num r u (fun x => (cut x).val)) (Y : Computes r u (fun x => List.ofFn (y x)))
    (J : Num r u left) (G : Num r u right) (S : Num r u s)
    (first : Serves r u U s (fun _ => encode (saved save point))) :
    Serves r u plan (fun x => s x + time x) (fun _ => encode (saved save payload)) := by
  refine RecorderConstructionWire.rows X (fun _ => point) (U := U) (P := branches)
    (t := time) input K S first ?_
  intro Z l v w p q H _ O Q
  have site := ChoiceCircuitCodec.site (c := p) H.fit O
  exact BranchCircuitEndpoint.serves hf C W P A cfg t (fun i => h (w i))
    (fun i => cut (w i)) (c := fun i => c (w i)) (j := fun i => j (w i))
    (site := fun i => (p i).site) (q := q) (y := fun i => y (w i))
    H.fit (H.get N) (H.get K) (H.get D) (H.get B) site (H.get Cut) Q
    (H.get Y) (H.get J) (H.get G)

end
end OwfCommit.SelectedQueryUniform
