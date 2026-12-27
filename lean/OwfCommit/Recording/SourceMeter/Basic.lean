import OwfCommit.Recording.SourceMeter.Source
import OwfCommit.Recording.SourceMeter.Query
import OwfCommit.Recording.Controller.Device
import OwfCommit.Recording.Controller.Padded
import OwfCommit.Recording.TrialWires.FinalWire
import OwfCommit.Extraction.HonestSuffix.Code

/-! Install the padded meter and the tagged verdict device at one
concrete sender query. Both use the same retained-bank factorization. -/
namespace OwfCommit.SourceMeter

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments PublicHashKey
open RecorderControllerSetup (installed inner)
open RecorderControllerConcrete (parameters)
open RecorderControllerNative (slice)
open RecorderControllerPadded (embed)
open GuessCircuitCompile (Device)
open RecorderControllerBudget (Space)
open SenderMachine (width memory)
open TrialWireFinalWire (bank)
open TrialWireValid (size)
open HeavySourceEstimate.Native (sourceGuessEffect)
open HeavySourceEstimate (estimator)
open RepairOperation (ipull)
open TrialSubspace (Same Run)
open TrialSubspace.Bank (Factors)
open HonestSuffixCode (Point)
open MeasuredProgramPlan (eval)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

section Queries

open OpeningDevice (Query Packed scale)
open StackProgramCode (Word)
open WordAlgorithmCalc (Computes)
open TargetReductionSchedule (Num)
open GuessCircuitCompile (Emits)
open ResponseSamplerData (Serves Access)
open RepairOperation (label)
open HonestSuffixCode (point)

variable {X Y : Type} {r L p w j g k : X → ℕ} {u : X → Word}
  {v : Query L → Word} {s : Y → ℕ} {a : Y → Word}
  {D : ∀ y : Query L, Device (2^p y.x)}

theorem serves (H : Packed r u v) (E : Emits (scale r) v D)
    (space : ∀ y, Space (D y) (j y.x) (g y.x) (k y.x))
    (P : Num r u p) (J : Num r u j) (G : Num r u g) (K : Num r u k) (W : Num r u w)
    (q : Y → Query L) (A : Access r u s a (fun y => (q y).x))
    (Q : Computes s a (fun y => point (q y).val)) :
    Serves s a (fun y => ((space (q y)).run (w (q y).x)).plan)
      (fun y => 12*(w (q y).x+1)+7) (fun _ => label) :=
  (RecorderControllerBudget.serves space H.base.fit (H.base.get P) (H.base.get J)
    (H.base.get G) (H.base.get K) (H.base.get W) E).pull (H.access q A Q)

end Queries

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n : ℕ) (h : (ProtocolGrid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : SenderMachine.Program) (b : ℕ)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n))
    (q : Point) (D : Device (memory A n))

local notation "G" => parameters I f n h sign a P A
local notation "X" => ((((G).setup b).input b).native)
local notation "pairs" => UniformEstimateCutoff.pairs ((G).precision b)
local notation "Bin" => Option (Fin (2*(pairs+1)+1))

variable {j g k : ℕ} (space : Space D j g k)

attribute [local irreducible] ProtocolGrid.schedule FiniteGateCompiler.precision
  RepairOperation.ipull TrialSubspace.Bank.Factors MeasuredProgramPlan.eval
  HeavyInstalledEstimate.estimateAt HeavySourceEstimate.estimator
  HeavySourceEstimate.Native.sourceGuessEffect UniformEstimateCutoff.pairs

local notation "e" => embed I f n h sign a P A j g
local notation "enc" => inner G (slice e)
local notation "length" => 12*(pairs+1)+7

theorem meter (equal : D.dilation.initᴴ * D.dilation.accept * D.dilation.init =
    sourceGuessEffect I f (SenderMachine.interpreter.circuit P A n) n h
      (HeavyInstalledEstimate.component I f n i) i sign q.1 q.2) (B : Bin → Operator (size (width A n) j g)) :
    enc (eval (space.run pairs).plan length [] B) =
      ipull ((X).estimate i q.1 q.2) (fun y => enc (B y)) :=
  RecorderControllerSource.estimate G b e i q.1 q.2 D.dilation equal
    (space.run pairs) (space.correct pairs) B

theorem slot (equal : D.dilation.initᴴ * D.dilation.accept * D.dilation.init =
    sourceGuessEffect I f (SenderMachine.interpreter.circuit P A n) n h
      (HeavyInstalledEstimate.component I f n i) i sign q.1 q.2) (E : Instrument Bin (memory A n))
    (same : Same E (estimator D.dilation pairs)) :
    Factors (bank G) E ((X).estimate i q.1 q.2) :=
  RecorderControllerSource.same_factors
    (RecorderControllerSource.factors G b i q.1 q.2 D.dilation equal) same

end
end OwfCommit.SourceMeter
