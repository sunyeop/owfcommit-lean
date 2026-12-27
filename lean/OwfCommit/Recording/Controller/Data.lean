import OwfCommit.Recording.Controller.Short
import OwfCommit.Recording.Controller.Eval
import OwfCommit.Recording.Controller.Physical
import OwfCommit.Recording.Controller.Domain
import OwfCommit.Hashing.TargetReduction.SourceBoard
import OwfCommit.Extraction.TerminalLift.Source

/-! A source controller works on ordinary sender storage. The two
certificates state the measured binary effect and the action of its
coherently tagged trial on the inner bank. -/
namespace OwfCommit.RecorderControllerData

open ClassicalInteraction Matrix
open PublicHashKey (Index)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter width)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain source precision memory embedding)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff normal)
open RecorderControllerRequest (Query Slot Packed LocalInput)
open RecorderControllerDomain (copies Bounds)
open RecorderControllerProgram (Generates Allocation)
open RecorderControllerGuard (Cells Short Laws ShortUniform)
open RecorderControllerSetup (installed)
open TargetReductionSourceKit (Board Enquiry Verifies)
open WordAlgorithmTrace (record)
open StackProgramCode (Word)
open AdaptiveTrial (Tagged)
open TrialSubspace.Bank (Factors)
open TerminalLiftSource (bank)
open HeavySourceEstimate.Native (sourceGuessEffect)
open RecorderControllerNative (trial)
open ResponseSamplerLabel (code read)
open FiniteGateSet (basis)
open UniformEstimateCutoff (pairs)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule FiniteGateCompiler.precision

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N) (L : Domain I N → ℕ)

local notation "M₀" => Domain I N
local notation "G₀" => source I f a large
local notation "b₀" => precision (d := d) I q a

abbrev m (x : M₀) := (G₀ x).precision (b₀ x)
abbrev padded (x : M₀) := (installed (G₀ x) (b₀ x)).padded
abbrev seed (d : ℕ → ℕ) (x : M₀) :=
  TreeSourceExtraction.fingerprintBits (d (size x)) (precision (d := d) I q a x)
abbrev pre := Query L (copies I f)
abbrev act := Enquiry L (copies I f) (m I f q a large)
  (padded I f q a large) (seed I q a d)
abbrev devices := Board L (copies I f) (m I f q a large)
  (fun x => width a.sender (size x)) size b₀ (padded I f q a large) (seed I q a d)

local notation "Y₀" => pre I f L
local notation "Z₀" => act I f q a large L
local notation "D₀" => devices I f q a large L
local notation "s₀" => seed I q a d

def useSeed (z : Z₀) := basis (s₀ z.q.x) z.tape

structure Correct (A : D₀) : Prop where
  guess : ∀ y : Y₀, (A.guess y).dilation.initᴴ * (A.guess y).dilation.accept *
      (A.guess y).dilation.init =
    sourceGuessEffect I f (G₀ y.x).circuit (size y.x)
      (normal I f _ (large.trans y.x.property))
      (HeavyInstalledEstimate.component I f (size y.x) y.i)
      y.i a.orientation y.t.val y.h.val
  body : ∀ z : Z₀, ∃ J, Factors (bank (G₀ z.q.x)) J
      (trial (G₀ z.q.x) (b₀ z.q.x) z.q.i z.q.t.val z.q.h.val) ∧
    Tagged (A.trial z) rfl J (fun o => code (size z.q.x) (b₀ z.q.x)
      (read I f (size z.q.x) (b₀ z.q.x) z.index (useSeed I f q a large L z) (some o)))
  verdict : Verifies A

structure Bundle where
  instruments : D₀
  headCode : Y₀ → Word
  argCode : Z₀ → Word
  packed : Packed size message headCode
  active : LocalInput size message argCode
  generated : Generates instruments size message headCode argCode
  correct : Correct I f q a large L instruments

end
end OwfCommit.RecorderControllerData
