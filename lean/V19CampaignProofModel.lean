import V19CampaignProofCode
import V19CampaignProofPipeline
import V19CampaignProofSelection
import V19FiniteProofDomain
import V19RecordProofPadded

/-! Identify the registered recorder at an ordinary public input with the recorder actually used to test the rows. -/
namespace OwfCommit.V19CampaignProofModel

open ClassicalInteraction
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19UniformSender (interpreter)
open V19UniformCollisionRegistration (Request)
open V19TargetProofRequest (cutoff)
open V19ResponderProofFlow (size message)
open V19ResponderProofRoutines (Domain)
open V19ResponderProofRoutines (source memory embedding)
open V19CampaignProofInput (Case)
open V19EndProofDilation (native)
open V19CampaignProofCode (reported)
open V19RecordProofSetup (rel)
open V19RecordProofNative (slice)
open V19CHVPrefixExecution (Schedule Queries Pick Coord)
open V19SourceExtraction (pivots)
open V19CampaignProofPipeline (seed tag)
open V19CampaignProofDraw (Mixtures)
open V19PropagateProof (precision precision_pos runQueries)
open V19InverterInstrument (challenge atTag)
open V19CHVJointOracle (labels)
open V19PooledInverterInstrument (Component Repetition)
open V19FiniteProofDomain (dummy)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
attribute [local irreducible] V19Grid.schedule V19CHVIdealBound.LowerBound

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
  (cfg : V19CHVDiscreteCut.Parameters) (t : ℕ) {N : ℕ} (large : cutoff I f ≤ N)

abbrev bits (x : Domain I N) := V19ResponderProofRoutines.precision (d := d) I q a x

abbrev system (x : Domain I N) :=
  let b := bits (d := d) I q a x
  (((source I f a large x).setup b).input b).native

def depth (i : ℕ) := V19CHVDiscreteCut.depth (pivots i (d i)) i a.extractionExponent cfg.cutoff

variable (x : Domain I N) (c : Component I f (size x)) (j : Repetition I f (size x))

local notation "X" => system I f q a large x
local notation "ctx" => PMF.pure (0 : Fin 1)
local notation "index₀" => size x
local notation "h₀" => V19TargetProofRequest.normal I f index₀ (large.trans x.property)
local notation "r₀" => precision (pivots index₀ (d index₀)) index₀ t

def calls : Queries X c j ctx :=
  runQueries X c j ctx (V19EmitProofRows.rows X c j cfg r₀ (precision_pos _ _ _))
    (depth (d := d) a cfg index₀)

def observation (y : Bits (d index₀)) :=
  labels (challenge X c j ctx (calls I f q a cfg t large x c j) y) (X).recorder.circuit.initial

theorem seed_fit {k : ℕ} (room : V19Parameters.output index₀ 0 + pivots index₀ (d index₀) ≤ k) :
    seed (normal₀ := h₀) c j ≤ k :=
  (Nat.sub_le _ _).trans room

theorem mix (l g : ℕ) : Mixtures
    (rel (source I f a large x) (bits (d := d) I q a x) (slice (embedding I f a large x l g)) 0) :=
  V19CampaignProofSelection.preserved _ _ _ _
    (V19RecordProofSetup.inner (source I f a large x) (slice (embedding I f a large x l g)))

variable (ideal : ∃ (cfg : V19CHVDiscreteCut.Parameters) (δ : ℝ), 0 < δ ∧
    V19CHVIdealBound.LowerBound (I := I) (f := f) cfg δ)

local notation "cal" => V19CHVIdealBound.calibration (I := I) (f := f) ideal

theorem reported_eq (i : Case I f) (small : N ≤ i.n) :
    reported interpreter (native I f) ideal a.sender a.orientation a.bindingExponent
      a.extractionExponent t i =
    observation I f (2*(cal).constant) a (cal).cfg t large (dummy I i.n small)
      i.slot.1 i.slot.2 i.y := rfl

end

end OwfCommit.V19CampaignProofModel
