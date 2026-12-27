import OwfCommit.Recording.ResponseSampler.Flow
import OwfCommit.Recording.ResponseSampler.Engine
import OwfCommit.Recording.ResponseSampler.Seal
import OwfCommit.Circuits.MeasuredPrograms.Endpoint
import OwfCommit.Hashing.TargetReduction.Schedule

/-! Compile the metered recorder. Agreement on successful outcomes suffices for equality of the complete observed distribution, including failure. -/
namespace OwfCommit.TargetReductionRealize

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmJoin
open TargetReductionSchedule (Num BitCode)
open PublicHashKey (Index)
open UniformCollisionBackend (Attack)
open UniformCollisionPublic (heavyCode)
open ResponseSamplerFlow (Case size message)
open ResponseSamplerMix (Runs Feed)
open ResponseSamplerTrial (pairWidth)
open ResponseSamplerPacked (coins)
open ResponseSamplerEngine (Engine Faithful run model law live budget)
open ResponseSamplerData (Serves Access)
open ResponseSamplerSeal (closedPlan)
open MeasuredProgramSpec (Specification record)
open MeasuredProgramPlan (Bounded)
open FairTapeMachine (WidthCode)
open NormalizationInput (Input inputs)
open HonestImplementationWidth (polynomial)
open IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2650
set_option maxHeartbeats 1500000
set_option quotPrecheck false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule

variable {d w : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {N : ℕ} {p k e : Case w N → ℕ}
    {normal : ∀ i : Case w N, (ProtocolGrid.schedule I.wire f).normal (size i) = true}
    {sign : Case w N → Bool}
    {Q : ∀ i : Case w N, PublicModel.Recorder I f (size i) (normal i) (sign i)}
    (E : ∀ i : Case w N, Engine (Q i) (p i) (k i))
    (hw : ∀ i, (Q i).W = 2^(e i)) (feed : Feed I w)

abbrev challenge {F : NativeTargetHash.Family} {I : Index F} (feed : Feed I w) (i : Case w N) :=
  fun x => I.wire.read (size i) (feed (size i) i.val.2 x)

abbrev plan (i : Case w N) (b : Bits (coins I f (size i) (e i))) :=
  run (E i) (hw i) (challenge (I := I) feed i) b

abbrev sealed (i : Case w N) (b : Bits (coins I f (size i) (e i))) :=
  closedPlan (plan E hw feed i b) (budget (E i))

abbrev kernel (i : Case w N) (b : Bits (coins I f (size i) (e i))) :=
  ((model (hw i) (challenge (I := I) feed i) b).run (Q i).circuit.initial).map Prod.fst

theorem runs (W : WidthCode w) (attack : Attack F)
    (registered : ∀ i, attack (size i) = heavyCode (Q i) (e i) (hw i))
    (faithful : ∀ i, Faithful (E i))
    (S : Specification size message (fun i => budget (E i)) (sealed E hw feed)) :
    Runs I attack feed := by
  have built := MeasuredProgramEndpoint.compile S
  apply ResponseSamplerFlow.runs W attack feed built (kernel (Q := Q) hw feed)
  · intro i
    rw [registered i]
    exact law (hw i) (challenge (I := I) feed i)
  · intro i b x
    rw [sealed,ResponseSamplerSeal.mass]
    exact live (E i) (hw i) (challenge (I := I) feed i) (faithful i) b x

end
end OwfCommit.TargetReductionRealize
