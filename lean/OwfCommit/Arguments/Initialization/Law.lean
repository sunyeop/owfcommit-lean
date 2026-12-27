import OwfCommit.Arguments.Initialization.Observe
import OwfCommit.Arguments.Initialization.Measured
import OwfCommit.Arguments.Initialization.Slice
import OwfCommit.Arguments.Initialization.Launch
import OwfCommit.Arguments.Implementation.Zero

/-! Exact agreement on the public report and the posterior private
register for every initial state. -/
namespace OwfCommit.ProverInitializationLaw

open ClassicalInteraction Matrix SimulatorCost FiniteGateSet
open UniformWordMachine (Machine)
open RoundSchedulePlan (Plan pad bytes)
open SimulationBranchTree (traces length_outcome outcome_injective)
open VerifierInputWalk (Steps)
open MeasuredGateError (kraus)
open AdaptivePath (Tree)
open CoherentSimulationPad (zeros)
open CoherentSimulationShape
open CoherentSimulationReport (answer verdict)
open CoherentSimulationStage (Bounded ComputesPlan state)
open SimulationBranchLayoutCode (forward)
open SimulationBranchLayoutLabel (label)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

open ProverInitializationScript (Script History probe)
open ProverInitializationBlock (block addr tree columns)
open ProverInitializationObserve (history marked)
open ProverInitializationLaunch (write decode_write)
open ProverInitializationSend (Reply)
open ArgumentImplementationCode (Boot)
open ArgumentImplementationZero (seed initial)
open SharedOpening (decodeReport blankState)
open NPStreamRounds (pair)
open PreKeyInstrument (measured)
open ProverInstruments (State)

variable {X : Type} (B : Setup) (M : Machine) (S : Script (2^B.p) B.k X)
    (valid : S.Valid) (ok : ComputesPlan B M (fun _ => S.plan)) (zero : B.c = 0)

include valid ok zero in
theorem joint (ρ : State (2^B.p)) :
    (measured (probe (block B M).word) ρ).map
      (fun z => (S.value (history B M z.1),z.2)) = S.run B.t ρ := by
  have size : Bounded B (fun _ => S.plan) := ⟨fun _ h _ a e => valid h a e⟩
  let a := addr B M S.plan size
  let K := (tree B S.plan).product
  have mat := columns B M S.plan size ok zero
  have yes := ProverInitializationSlice.yes (p := B.p) (e := workspace B M+2) (block B M).steps a K mat
  have no := ProverInitializationSlice.no (p := B.p) (e := workspace B M+2) (block B M).steps a K mat
  refine ProverInitializationMeasured.record S B.t [] (block B M).word
    (fun i => S.value (history B M i)) a yes no ?_ ρ
  intro p
  exact congrArg S.value (marked B M S.plan (ProverInitializationBlock.length B S.plan p))

variable (A : Script (2^B.p) B.k Reply) (works : ComputesPlan B M (fun _ => A.plan))

def boot : Boot B.p where
  seed := seed B.p
  first := block B M
  reply i := write (A.value (history B M i))

include works zero in
theorem run (good : A.Valid) :
    (boot B M A).run =
      (A.run B.t (blankState 0)).map (NPStreamRounds.read pair) := by
  let Q := (boot B M A).first.send (boot B M A).reply
  have eq : (HeavyParentInstrument.Program.send Q).run (blankState 0) =
      A.run B.t (blankState 0) := by
    refine Eq.trans ?_ (joint B M A good works zero _)
    apply congrArg (PMF.map · (measured (probe (block B M).word) (blankState 0)))
    funext i
    exact congrArg (fun o => (o,i.2)) (decode_write _)
  change Q.run (seed B.p).initial = _
  rw [initial,← HeavyParentInstrument.Program.run_send,eq]
  rfl

end
end OwfCommit.ProverInitializationLaw
