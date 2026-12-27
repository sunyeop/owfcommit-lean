import OwfCommit.Recording.ResponseSampler.Reached
import OwfCommit.Recording.ResponseSampler.Engine

/-! Transfer the measured law using only source and mask contexts from reachable prefixes. -/
namespace OwfCommit.ResponseSamplerChecked

open ClassicalInteraction NativeSenderOpening MeasuredProgramPlan
open NativeTargetHash PublicHashKey
open ResponseSamplerReach (Ready)
open ResponseSamplerReached (full_final)
open ResponseSamplerPost (total offset postTime later)
open ResponseSamplerLink (Final)
open ResponseSamplerMass (Starts padTo)
open ResponseSamplerLocal (bind constant)
open ResponseSamplerBranch (Choose)
open ResponseSamplerTrial (pairWidth joint)
open ResponseSamplerPacked (coins dispatch draw)
open RecorderControllerDriver (Stages driver)
open RecorderControllerErase (data Lists projected)
open PooledInverterInstrument (Component Repetition)
open PooledInverterSynthesis (decode)
open PreKeyExecution (boundary)
open TwoPhaseCommitment (splitTape)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule
open private OwfCommit.OrderedArrival.answer_fits from OwfCommit.Binding.Ordered.OrderedArrival
open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.TrialDilation.memory_positive from OwfCommit.Recording.Estimates.TrialDilation
open ResponseSamplerEngine (Engine terminal table path copy pick duration fits duration_le
  model run budget steps)

variable {d : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}
    {n p k : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
    (Q : PublicModel.Recorder I f n h sign)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "J" => Component I f n
local notation "T" => Repetition I f n

variable {Q} (E : Engine Q p k)

structure Faithful where
  operation : ∀ c, Ready (driver Q c E.operations) (data Q c) (projected Q c) S n R (total S n R)
  seed : ∀ c, Starts ((operation c).rel 0) Q.circuit.initial E.setup E.start
  read : ∀ c j t x a v b, Final ((operation c).rel (total S n R))
    (E.terminal c j t x a v b) E.finish (terminal Q c j t x a v b)

variable {w : ℕ} (hw : Q.W = 2^w) (feed : Choose F n)

variable (H : Faithful E)

include H in
theorem path_final (c : J) (j : T) (t : KeyInjection.Tape S n) (l : Bits w) :
    Final ((H.operation c).rel 0) (path E hw feed c j t l) (duration E c j)
      (ResponseSamplerNested.atCopy I f Q.circuit R n w (data Q)
        (fun a m => table hw (projected Q a m)) (fun _ => false) Q.reflects sign
        (OwfCommit.PublicModel.positive I f h)
        ⟨0,OwfCommit.TrialDilation.memory_positive Q.circuit⟩ feed c j t l) :=
  full_final (driver Q c E.operations) I f n w R (copy I f n c j) (pick hw)
    (PrivateStopping.componentActive S n c) (table hw) (fun _ => false) (E.terminal c j)
    E.finish feed (data Q c) (projected Q c) (terminal Q c j) (H.operation c)
    (H.read c j) h (fits I f n h _) t l

include H in
theorem live (b : Bits (coins I f n w)) (x : Bits (pairWidth F n)) :
    ((((model hw feed b).run Q.circuit.initial).map Prod.fst) (some x)).toReal =
      MeasuredProgramPlan.probability (run E hw feed b) (budget E) (some x) 0 := by
  unfold ResponseSamplerEngine.run model dispatch
  dsimp only
  cases decode I f n (splitTape (PooledInverterSynthesis.width I f n) _ b).1 with
  | none => simp [ResponseSamplerMass.none_point,PMF.pure_map,PMF.pure_apply]
  | some z =>
    let a := (splitTape (PooledInverterSynthesis.width I f n) _ b).2
    let l := splitTape ((S).copies.receiverCoins n) w a
    have good := path_final E hw feed H z.1 z.2 l.1 l.2
    refine ResponseSamplerMass.point (H.seed z.1) (t := steps E)
      (Q := padTo (path E hw feed z.1 z.2 l.1 l.2) (duration E z.1 z.2)) ?_ x
    intro test no
    rw [ResponseSamplerMass.eval_pad (duration_le E z.1 z.2)]
    exact good test no


end
end OwfCommit.ResponseSamplerChecked
