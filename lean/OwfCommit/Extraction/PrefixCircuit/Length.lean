import OwfCommit.Extraction.PrefixCircuit.Run
import OwfCommit.Extraction.PrefixCircuit.Reach
import OwfCommit.Extraction.QueryPrefix.Basic
import OwfCommit.Recording.Controller.PaddedLimits
import OwfCommit.Extraction.ChoiceCircuit.Codec






/-! A uniform length bound on every point that can survive the early
recorder and the selected prefix. It is independent of the number of
bits made available to the physical controller for each instruction. -/
namespace OwfCommit.PrefixCircuit

open ClassicalInteraction NativeSenderOpening
open StackProgramCode StackProgramCompose
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth WordAlgorithmMul
open WordAlgorithmTrace (record)
open ResponseSamplerOption (encode)
open ResponseSamplerDriver (Driver Record)
open ResponseSamplerSpace (Limits capacity)
open ResponseSamplerCodec (Codec)
open ResponseSamplerSequence (earlierSteps)
open PublicHashKey (Index)
open LengthNormalization (Secure)
open FairTapeMachine (WidthCode)
open IndexedWireHash (Code)
open TargetReductionSchedule (Num)
open SelectedSourceIH (copyStart)
open MarkedDecomposition (componentCopies)
open ResponseSamplerDispatch (codec)
open RecorderControllerErase (Lists data projected)
open OperationalPooledCHV CHVPrefixExecution
open RecorderConstructionHistory (run step ticks)
open PrivateStopping (componentActive)
open HonestSuffixCode (point Point)
open MeasuredProgramPlan (Plan)
open SenderMachine (Program width observer)
open RecorderControllerConcrete (parameters)
open RecorderControllerPadded (operations)
open RecorderControllerNative (Routines)
open RecorderControllerSetup (installed)
open RecorderControllerDriver (driver)
open TrialWireValid (size)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 2800
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}

section History

variable {I : Index F} {f : FunctionFamily d} {n a b p k : ℕ}
    {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
    (T : Native I f n h sign a b)
    (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
    (P : Driver T.recorder.circuit (Lists T.recorder) (2^p) k)
    {g : T.recorder.circuit.Control → Word}
    {buffer : Lists T.recorder → Word}

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "i₀" => componentCopies S n c j
local notation "m₀" => projected T.recorder c (data T.recorder c).initial
local notation "clock" => copyStart I.wire f n i₀
local notation "C₀" => T.recorder.circuit
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "A" => (⟨g,buffer⟩ : Codec C₀ (Lists T.recorder))
local notation "choice" => PreKeyRecorder.choose (W := T.recorder.W) I f n
local notation "active" => componentActive S n c

theorem run_length {bound stop : ℕ}
    (H : Limits P A R n bound) (late : clock ≤ stop)
    (hist : List (Bits k)) {q : Coord T} (hit : (run T c j P).output hist = some q) :
    (sendPoint g q).length ≤ capacity bound stop := by
  let coin := (ResponseSamplerLocal.map
    (HonestSuffixCoins.draw p k (SourceCoinsEarlier.width I f n i₀))
    (SourceCoinsEarlier.z I f n i₀)).output (hist.take 1)
  let z := RecorderConstructionHistory.selectedTape (normal₀ := h) c j coin
  let prior := earlierSteps P S n R choice active z m₀ clock
  change ((prior.output (hist.drop 1)).map fun x => (x.1,x.2.1)) = some q at hit
  obtain ⟨row,eq,rfl⟩ := Option.map_eq_some_iff.mp hit
  have valid := ResponseSamplerSpace.prefixValid H choice active z m₀ clock (hist.drop 1)
  have len := ResponseSamplerSpace.size H valid late
  change (encode (A).state (prior.output (hist.drop 1))).length ≤ _ at len
  rw [eq] at len
  simp only [encode,List.length_cons,Codec.state,Codec.fields,List.length_append,
    GraphWire.frame_length,sendPoint] at len ⊢
  omega

end History

section Physical
variable (A : Program) (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool)
    (a : ℕ) (P : BitProtocol) (b : ℕ) (left right : ℕ)
    {k s l r : ℕ}
    (bound : A.gates.fuel n ≤ k)
    (U : Routines (parameters I f n h sign a P A) b
      (width A n+left+2+(right+2)) k s l r)
    (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
    (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))

local notation "G" => parameters I f n h sign a P A
local notation "T" => (((G).setup b).input b).native
local notation "Q" => installed G b
local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "O" => operations I f n h sign a P A b left right bound U
local notation "M" => SenderMachine.width A n+left+2+(right+2)



local notation "D" => driver (Q) c (O)
local notation "i₀" => componentCopies S n c j

def initialBound (t : ℕ) :=
  capacity (t+(observer A).fuel n) ((S).copies.count n * (S).copies.span n)

theorem early_length {t : ℕ} (traffic : HonestImplementationTraffic.Width R n t)
    (hist : List (Bits k)) {q : Point}
    (hit : (RecorderConstructionHistory.run T c j D).output hist = some q) : (point q).length ≤ initialBound A I f n t := by
  let stub : Codec (Q).circuit (Lists Q) := ⟨id,fun _ => []⟩
  have limits : Limits D stub R n (t+(observer A).fuel n) := by
    constructor
    · intro row
      obtain ⟨X,Y⟩ := traffic row
      exact ⟨fun m e => (X m e).trans (Nat.le_add_right _ _),
        fun v m e => (Y v m e).trans (Nat.le_add_right _ _)⟩
    · intro m
      exact Nat.zero_le _
    · exact Nat.zero_le _
    · intro site row u g e eq
      have out := MeasuredProgramExtend.output left right (SenderCircuitPlan.send A n k site row u)
      exact (SenderCircuitPlan.lengths A n k P site row u g
        (m := e.1) (next := e.2) ((congrFun out g).symm.trans eq)).2.trans (Nat.le_add_left _ _)
  exact run_length T c j D (buffer := fun _ => []) (g := id) limits
    (Nat.mul_le_mul_right _ (i₀).isLt.le) _ hit

local notation "digits₀" => ticks T c j D
local notation "W" => (fun (p : Pick T) (z : Point) =>
  QueryPrefix.pre A I f n k left right i₀ p.site z)

theorem first_length (pick : Plan (Option (Pick T)) (2^(M)) k) {t : ℕ}
    (traffic : HonestImplementationTraffic.Width R n t)
    (hist : List (Bits k)) {z : Pick T} {q : Point}
    (out : (RecorderConstructionChoice.first T pick (run T c j D) digits₀ W).output hist =
      some (z,q)) :
    (point q).length ≤ QueryPrefix.limit A I f n (initialBound A I f n t) := by
  obtain ⟨w,histo,job⟩ := reaches T pick (run T c j D) digits₀ W hist out
  have len := early_length A I f n h sign a P b left right bound U c j traffic _ histo
  exact QueryPrefix.length A I f n k left right i₀ z.site len _ job

end Physical

section Bounds
variable {I : Index F} {f : FunctionFamily d} (hf : Secure f) (C : Code I) (W : WidthCode d)
    (A : Program)
    {Y : Type} {r n : Y → ℕ} {u : Y → Word}
include hf C W

theorem reserve (input : Fits r u) (N : Num r u n) :
    ∃ t : ℕ → ℕ, (∀ i, HonestImplementationTraffic.Width (ExchangeGrammar.rule I.wire f) i (t i)) ∧
      Poly r (fun x => QueryPrefix.limit A I f (n x) (initialBound A I f (n x) (t (n x)))) := by
  obtain ⟨t,poly,traffic⟩ := HonestImplementationTraffic.limits hf C W
  refine ⟨t,traffic,QueryPrefix.limit_poly C W A f input N ?_⟩
  have sec := WordAlgorithmJoin.size input N
  have schedule := HonestImplementationPrograms.build f C W input N
  exact ResponseSamplerSpace.poly ((poly.compose (a := n) sec).add (sec.fuel (observer A)))
    (WordAlgorithmJoin.size input (times input schedule.count schedule.span))

end Bounds
end
end OwfCommit.PrefixCircuit
