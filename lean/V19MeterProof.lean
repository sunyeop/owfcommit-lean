import V19MeterProofSource
import V19MeterProofQuery
import V19RecordProofDevice
import V19RecordProofPadded
import V19SlotProofFinalWire
import V19TailProofCode

/-! Install the padded meter and the tagged verdict device at one
concrete sender query. Both use the same retained-bank factorization. -/
namespace OwfCommit.V19MeterProof

open ClassicalInteraction Matrix NativeSenderOpening ProverInstruments V19PublicKey
open V19RecordProofSetup (installed inner)
open V19RecordProofConcrete (parameters)
open V19RecordProofNative (slice)
open V19RecordProofPadded (embed)
open V19GuessProofCompile (Device)
open V19RecordProofBudget (Space)
open V19UniformSender (width memory)
open V19SlotProofFinalWire (bank)
open V19SlotProofValid (size)
open V19HeavySourceEstimate.Native (sourceGuessEffect)
open V19HeavySourceEstimate (estimator)
open V19MotionProof (ipull)
open V19GaugeProof (Same Run)
open V19GaugeProof.Bank (Factors)
open V19TailProofCode (Point)
open V19FlowProofPlan (eval)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false

section Queries

open V19FinalProof (Query Packed scale)
open V19StackProofCode (Word)
open V19RoutineProofCalc (Computes)
open V19TargetProofSchedule (Num)
open V19GuessProofCompile (Emits)
open V19ResponderProofData (Serves Access)
open V19MotionProof (label)
open V19TailProofCode (point)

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
  (V19RecordProofBudget.serves space H.base.fit (H.base.get P) (H.base.get J)
    (H.base.get G) (H.base.get K) (H.base.get W) E).pull (H.access q A Q)

end Queries

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
    (n : ℕ) (h : (V19Grid.schedule I.wire f).normal n = true) (sign : Bool) (a : ℕ)
    (P : BitProtocol) (A : V19UniformSender.Program) (b : ℕ)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n))
    (q : Point) (D : Device (memory A n))

local notation "G" => parameters I f n h sign a P A
local notation "X" => ((((G).setup b).input b).native)
local notation "pairs" => V19UniformEstimateCutoff.pairs ((G).precision b)
local notation "Bin" => Option (Fin (2*(pairs+1)+1))

variable {j g k : ℕ} (space : Space D j g k)

attribute [local irreducible] V19Grid.schedule V19FiniteGateCompiler.precision
  V19MotionProof.ipull V19GaugeProof.Bank.Factors V19FlowProofPlan.eval
  V19HeavyInstalledEstimate.estimateAt V19HeavySourceEstimate.estimator
  V19HeavySourceEstimate.Native.sourceGuessEffect V19UniformEstimateCutoff.pairs

local notation "e" => embed I f n h sign a P A j g
local notation "enc" => inner G (slice e)
local notation "length" => 12*(pairs+1)+7

theorem meter (equal : D.dilation.initᴴ * D.dilation.accept * D.dilation.init =
    sourceGuessEffect I f (V19UniformSender.interpreter.circuit P A n) n h
      (V19HeavyInstalledEstimate.component I f n i) i sign q.1 q.2) (B : Bin → Operator (size (width A n) j g)) :
    enc (eval (space.run pairs).plan length [] B) =
      ipull ((X).estimate i q.1 q.2) (fun y => enc (B y)) :=
  V19RecordProofSource.estimate G b e i q.1 q.2 D.dilation equal
    (space.run pairs) (space.correct pairs) B

theorem slot (equal : D.dilation.initᴴ * D.dilation.accept * D.dilation.init =
    sourceGuessEffect I f (V19UniformSender.interpreter.circuit P A n) n h
      (V19HeavyInstalledEstimate.component I f n i) i sign q.1 q.2) (E : Instrument Bin (memory A n))
    (same : Same E (estimator D.dilation pairs)) :
    Factors (bank G) E ((X).estimate i q.1 q.2) :=
  V19RecordProofSource.same_factors
    (V19RecordProofSource.factors G b i q.1 q.2 D.dilation equal) same

end
end OwfCommit.V19MeterProof
