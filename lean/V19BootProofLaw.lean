import V19BootProofObserve
import V19BootProofMeasured
import V19BootProofSlice
import V19BootProofLaunch
import V19BridgeProofZero

/-! Exact agreement on the public report and the posterior private
register for every initial state. -/
namespace OwfCommit.V19BootProofLaw

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19UniformWordMachine (Machine)
open V19ScheduleProofPlan (Plan pad bytes)
open V19PathProofTree (traces length_outcome outcome_injective)
open V19DecodeProofWalk (Steps)
open V19MeasuredGateError (kraus)
open V19AdaptivePath (Tree)
open V19CoherentProofPad (zeros)
open V19CoherentProofShape
open V19CoherentProofReport (answer verdict)
open V19CoherentProofStage (Bounded ComputesPlan state)
open V19PathProofLayoutCode (forward)
open V19PathProofLayoutLabel (label)
open ProverResponseLaw (insert)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2400

open V19BootProofScript (Script History probe)
open V19BootProofBlock (block addr tree columns)
open V19BootProofObserve (history marked)
open V19BootProofLaunch (write decode_write)
open V19BootProofSend (Reply)
open V19BridgeProofCode (Boot)
open V19BridgeProofZero (seed initial)
open V19SharedOpening (decodeReport blankState)
open V19NPStreamRounds (pair)
open V19RecorderInstrument (measured)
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
  have yes := V19BootProofSlice.yes (p := B.p) (e := workspace B M+2) (block B M).steps a K mat
  have no := V19BootProofSlice.no (p := B.p) (e := workspace B M+2) (block B M).steps a K mat
  refine V19BootProofMeasured.record S B.t [] (block B M).word
    (fun i => S.value (history B M i)) a yes no ?_ ρ
  intro p
  exact congrArg S.value (marked B M S.plan (V19BootProofBlock.length B S.plan p))

variable (A : Script (2^B.p) B.k Reply) (works : ComputesPlan B M (fun _ => A.plan))

def boot : Boot B.p where
  seed := seed B.p
  first := block B M
  reply i := write (A.value (history B M i))

include works zero in
theorem run (good : A.Valid) :
    (boot B M A).run =
      (A.run B.t (blankState 0)).map (V19NPStreamRounds.read pair) := by
  let Q := (boot B M A).first.send (boot B M A).reply
  have eq : (V19HeavyParentInstrument.Program.send Q).run (blankState 0) =
      A.run B.t (blankState 0) := by
    refine Eq.trans ?_ (joint B M A good works zero _)
    apply congrArg (PMF.map · (measured (probe (block B M).word) (blankState 0)))
    funext i
    exact congrArg (fun o => (o,i.2)) (decode_write _)
  change Q.run (seed B.p).initial = _
  rw [initial,← V19HeavyParentInstrument.Program.run_send,eq]
  rfl

end
end OwfCommit.V19BootProofLaw
