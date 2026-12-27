import OwfCommit.Recording.Construction.Code
import OwfCommit.Recording.Construction.Pipeline
import OwfCommit.Recording.Construction.Selection
import OwfCommit.Circuits.ControllerBounds.Domain
import OwfCommit.Recording.Controller.Padded

/-! Identify the registered recorder at an ordinary public input with the recorder actually used to test the rows. -/
namespace OwfCommit.RecorderConstructionModel

open ClassicalInteraction
open PublicHashKey (Index)
open IndexedWireHash (Code)
open SenderMachine (interpreter)
open UniformCollisionRegistration (Request)
open TargetReductionRequest (cutoff)
open ResponseSamplerFlow (size message)
open ResponseSamplerRoutines (Domain)
open ResponseSamplerRoutines (source memory embedding)
open RecorderConstructionInput (Case)
open SenderMemoryDilation (native)
open RecorderConstructionCode (reported)
open RecorderControllerSetup (rel)
open RecorderControllerNative (slice)
open CHVPrefixExecution (Schedule Queries Pick Coord)
open TreeSourceExtraction (pivots)
open RecorderConstructionPipeline (seed tag)
open RecorderConstructionDraw (Mixtures)
open EffectBound (precision precision_pos runQueries)
open InverterInstrument (challenge atTag)
open CHVJointOracle (labels)
open PooledInverterInstrument (Component Repetition)
open ControllerBoundDomain (onesInput)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
attribute [local irreducible] ProtocolGrid.schedule CHVIdealBound.LowerBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
  (cfg : CHVDiscreteCut.Parameters) (t : ℕ) {N : ℕ} (large : cutoff I f ≤ N)

abbrev bits (x : Domain I N) := ResponseSamplerRoutines.precision (d := d) I q a x

abbrev system (x : Domain I N) :=
  let b := bits (d := d) I q a x
  (((source I f a large x).setup b).input b).native

def depth (i : ℕ) := CHVDiscreteCut.depth (pivots i (d i)) i a.extractionExponent cfg.cutoff

variable (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "X" => system I f q a large x
local notation "ctx" => PMF.pure (0 : Fin 1)
local notation "index₀" => size x
local notation "h₀" => TargetReductionRequest.normal I f index₀ (large.trans x.property)
local notation "r₀" => precision (pivots index₀ (d index₀)) index₀ t

def calls : Queries X c j ctx :=
  runQueries X c j ctx (RowSynthesisRows.rows X c j cfg r₀ (precision_pos _ _ _))
    (depth (d := d) a cfg index₀)

def observation (y : Bits (d index₀)) :=
  labels (challenge X c j ctx (calls I f q a cfg t large x c j) y) (X).recorder.circuit.initial

theorem seed_fit {k : ℕ} (room : ThresholdParameters.output index₀ 0 + pivots index₀ (d index₀) ≤ k) :
    seed (normal₀ := h₀) c j ≤ k :=
  (Nat.sub_le _ _).trans room

theorem mix (l g : ℕ) : Mixtures
    (rel (source I f a large x) (bits (d := d) I q a x) (slice (embedding I f a large x l g)) 0) :=
  RecorderConstructionSelection.preserved _ _ _ _
    (RecorderControllerSetup.inner (source I f a large x) (slice (embedding I f a large x l g)))

variable (ideal : ∃ (cfg : CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)

local notation "cal" => CHVIdealBound.calibration (I := I) (f := f) ideal

theorem reported_eq (i : Case I f) (small : N ≤ i.n) :
    reported interpreter (native I f) ideal a.sender a.orientation a.bindingExponent
      a.extractionExponent t i =
    observation I f (2*(cal).constant) a (cal).cfg t large (onesInput I i.n small)
      i.slot.1 i.slot.2 i.y := rfl

end

end OwfCommit.RecorderConstructionModel
