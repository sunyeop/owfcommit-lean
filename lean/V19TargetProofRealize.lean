import V19ResponderProofFlow
import V19ResponderProofEngine
import V19ResponderProofSeal
import V19FlowProofEndpoint
import V19TargetProofSchedule

/-! Compile the metered recorder. Agreement on successful outcomes suffices for equality of the complete observed distribution, including failure. -/
namespace OwfCommit.V19TargetProofRealize

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofJoin
open V19TargetProofSchedule (Num BitCode)
open V19PublicKey (Index)
open V19UniformCollisionBackend (Attack)
open V19UniformCollisionPublic (heavyCode)
open V19ResponderProofFlow (Case size message)
open V19ResponderProofMix (Runs Feed)
open V19ResponderProofTrial (pairWidth)
open V19ResponderProofPacked (coins)
open V19ResponderProofEngine (Engine Faithful run model law live budget)
open V19ResponderProofData (Serves Access)
open V19ResponderProofSeal (closedPlan)
open V19FlowProofSpec (Specification record)
open V19FlowProofPlan (Bounded)
open V19FairTapeMachine (WidthCode)
open V19PadProofInput (Input inputs)
open V19HonestProofWidth (polynomial)
open V19IndexedWireHash (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2650
set_option maxHeartbeats 1500000
set_option quotPrecheck false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d w : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    {N : ℕ} {p k e : Case w N → ℕ}
    {normal : ∀ i : Case w N, (V19Grid.schedule I.wire f).normal (size i) = true}
    {sign : Case w N → Bool}
    {Q : ∀ i : Case w N, V19PublicModel.Recorder I f (size i) (normal i) (sign i)}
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
  have built := V19FlowProofEndpoint.compile S
  apply V19ResponderProofFlow.runs W attack feed built (kernel (Q := Q) hw feed)
  · intro i
    rw [registered i]
    exact law (hw i) (challenge (I := I) feed i)
  · intro i b x
    rw [sealed,V19ResponderProofSeal.mass]
    exact live (E i) (hw i) (challenge (I := I) feed i) (faithful i) b x

end
end OwfCommit.V19TargetProofRealize
