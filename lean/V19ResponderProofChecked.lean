import V19ResponderProofReached
import V19ResponderProofEngine

/-! Transfer the measured law using only source and mask contexts from reachable prefixes. -/
namespace OwfCommit.V19ResponderProofChecked

open ClassicalInteraction NativeSenderOpening V19FlowProofPlan
open NativeTargetHash V19PublicKey
open V19ResponderProofReach (Ready)
open V19ResponderProofReached (full_final)
open V19ResponderProofPost (total offset postTime later)
open V19ResponderProofLink (Final)
open V19ResponderProofMass (Starts padTo)
open V19ResponderProofLocal (bind constant)
open V19ResponderProofBranch (Choose)
open V19ResponderProofTrial (pairWidth joint)
open V19ResponderProofPacked (coins dispatch draw)
open V19RecordProofDriver (Stages driver)
open V19RecordProofErase (data Lists projected)
open V19PooledInverterInstrument (Component Repetition)
open V19PooledInverterSynthesis (decode)
open V19PreKeyExecution (boundary)
open TwoPhaseCommitment (splitTape)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule
open private OwfCommit.V19OrderedArrival.answer_fits from V19OrderedArrival
open private OwfCommit.V19PublicModel.positive from V19PublicModel
open private OwfCommit.V19TrialDilation.memory_positive from V19TrialDilation
open V19ResponderProofEngine (Engine terminal table path copy pick duration fits duration_le
  model run budget steps)

variable {d : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}
    {n p k : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool}
    (Q : V19PublicModel.Recorder I f n h sign)

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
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
theorem path_final (c : J) (j : T) (t : V19KeyInjection.Tape S n) (l : Bits w) :
    Final ((H.operation c).rel 0) (path E hw feed c j t l) (duration E c j)
      (V19ResponderProofNested.atCopy I f Q.circuit R n w (data Q)
        (fun a m => table hw (projected Q a m)) (fun _ => false) Q.reflects sign
        (OwfCommit.V19PublicModel.positive I f h)
        ⟨0,OwfCommit.V19TrialDilation.memory_positive Q.circuit⟩ feed c j t l) :=
  full_final (driver Q c E.operations) I f n w R (copy I f n c j) (pick hw)
    (V19PrivateStopping.componentActive S n c) (table hw) (fun _ => false) (E.terminal c j)
    E.finish feed (data Q c) (projected Q c) (terminal Q c j) (H.operation c)
    (H.read c j) h (fits I f n h _) t l

include H in
theorem live (b : Bits (coins I f n w)) (x : Bits (pairWidth F n)) :
    ((((model hw feed b).run Q.circuit.initial).map Prod.fst) (some x)).toReal =
      V19FlowProofPlan.probability (run E hw feed b) (budget E) (some x) 0 := by
  unfold V19ResponderProofEngine.run model dispatch
  dsimp only
  cases decode I f n (splitTape (V19PooledInverterSynthesis.width I f n) _ b).1 with
  | none => simp [V19ResponderProofMass.none_point,PMF.pure_map,PMF.pure_apply]
  | some z =>
    let a := (splitTape (V19PooledInverterSynthesis.width I f n) _ b).2
    let l := splitTape ((S).copies.receiverCoins n) w a
    have good := path_final E hw feed H z.1 z.2 l.1 l.2
    refine V19ResponderProofMass.point (H.seed z.1) (t := steps E)
      (Q := padTo (path E hw feed z.1 z.2 l.1 l.2) (duration E z.1 z.2)) ?_ x
    intro test no
    rw [V19ResponderProofMass.eval_pad (duration_le E z.1 z.2)]
    exact good test no


end
end OwfCommit.V19ResponderProofChecked

