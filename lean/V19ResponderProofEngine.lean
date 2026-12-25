import V19ResponderProofMass
import V19ResponderProofClose
import V19ResponderProofPacked
import V19RecordProofDriver

/-! Assemble each public clock operation into an exact measured plan with a common duration across all selector branches. -/
namespace OwfCommit.V19ResponderProofEngine

open ClassicalInteraction NativeSenderOpening V19FlowProofPlan
open NativeTargetHash V19PublicKey
open V19ResponderProofDriver (Ready)
open V19ResponderProofClose (Output full ticks full_final)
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

variable {d : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}
    {n p k : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool}
    (Q : V19PublicModel.Recorder I f n h sign)

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
local notation "J" => Component I f n
local notation "T" => Repetition I f n

abbrev copy (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (c : Component I f n) (j : Repetition I f n) :=
  V19MarkedDecomposition.componentCopies (V19Grid.schedule I.wire f) n c j

structure Engine (p k : ℕ) where
  setup : Plan Unit (2^p) k
  start : ℕ
  operations : Stages Q (2^p) k
  terminal : J → T → Output I f n Q.circuit (2^p) k
  finish : ℕ

variable {Q} (E : Engine Q p k)

abbrev period := E.operations.captureTime + E.operations.sendTime + E.operations.postTime
abbrev steps := total S n R * period E + E.finish
abbrev budget := E.start + steps E

abbrev terminal (Q : V19PublicModel.Recorder I f n h sign) (c : J) (j : T) :=
  V19UniformCollisionReadout.terminalCode I f Q.circuit R n (copy I f n c j) Q.reflects sign
    (OwfCommit.V19PublicModel.positive I f h)
    ⟨0,OwfCommit.V19TrialDilation.memory_positive Q.circuit⟩

structure Faithful where
  operation : ∀ c, Ready (driver Q c E.operations) (data Q c) (projected Q c) (total S n R)
  seed : ∀ c, Starts ((operation c).rel 0) Q.circuit.initial E.setup E.start
  read : ∀ c j t x a v b, Final ((operation c).rel (total S n R))
    (E.terminal c j t x a v b) E.finish (terminal Q c j t x a v b)

variable {w : ℕ} (hw : Q.W = 2^w) (feed : Choose F n)

abbrev table (a : Lists Q) (i : Fin ((S).copies.count n)) (l : Fin (2^w)) :=
  a i (Fin.cast hw.symm l)

abbrev pick (i : Fin ((S).copies.count n)) (t : Transcript) (m : Message) (a : Lists Q) :=
  V19ScheduledRecorder.choose I f n i t m (table hw a)

abbrev duration (c : J) (j : T) :=
  ticks (driver Q c E.operations) I f n R (copy I f n c j) E.finish


def path (c : J) (j : T) (t : V19KeyInjection.Tape S n) (l : Bits w) :=
  let i := copy I f n c j
  let z := (V19KeyInjection.layout S n i t).2
  full (driver Q c E.operations) I f n w R i z (pick hw)
    (V19PrivateStopping.componentActive S n c) (table hw) (fun _ => false)
    (E.terminal c j) feed (PermutationDecoder.binary _ l) (projected Q c (data Q c).initial)

def prepared (c : J) (j : T) (t : V19KeyInjection.Tape S n) (l : Bits w) :=
  bind E.setup E.start fun _ => padTo (path E hw feed c j t l) (duration E c j)

def run (b : Bits (coins I f n w)) : Plan (Option (Bits (pairWidth F n))) (2^p) k :=
  let parts := splitTape (V19PooledInverterSynthesis.width I f n) _ b
  let fields := splitTape ((S).copies.receiverCoins n) w parts.2
  (decode I f n parts.1).elim (constant none) fun z => prepared E hw feed z.1 z.2 fields.1 fields.2

abbrev model (b : Bits (coins I f n w)) :=
  dispatch I f Q.circuit R n w (data Q)
    (fun c m => table hw (projected Q c m)) (fun _ => false) Q.reflects sign
    (OwfCommit.V19PublicModel.positive I f h)
    ⟨0,OwfCommit.V19TrialDilation.memory_positive Q.circuit⟩ feed b

theorem law :
    joint (V19UniformCollisionPublic.heavyCode Q w hw) feed =
      (PMF.uniformOfFintype (Bits (coins I f n w))).bind fun b =>
        ((model hw feed b).run Q.circuit.initial).map Prod.fst :=
  draw I f Q.circuit R n w (data Q)
    (fun c m => table hw (projected Q c m)) (fun _ => false) Q.reflects sign
    (OwfCommit.V19PublicModel.positive I f h)
    ⟨0,OwfCommit.V19TrialDilation.memory_positive Q.circuit⟩ feed

theorem fits (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (normal : (V19Grid.schedule I.wire f).normal n = true)
    (i : Fin ((V19Grid.schedule I.wire f).copies.count n)) :
    offset (V19Grid.schedule I.wire f) n i ≤
      total (V19Grid.schedule I.wire f) n (V19Abort.rule I.wire f) :=
  OwfCommit.V19OrderedArrival.answer_fits (V19Grid.schedule I.wire f) n
    (V19Abort.rule I.wire f) i normal

theorem duration_le (c : J) (j : T) : duration E c j ≤ steps E := by
  let i := copy I f n c j
  have ht := fits I f n h i
  have add : boundary S n i + 1 + 1 + later S n R i = total S n R :=
    Nat.add_sub_of_le ht
  have small : E.operations.sendTime ≤ period E := by unfold period; omega
  change (boundary S n i+1)*period E +
    (period E + later S n R i*E.operations.sendTime+E.finish) ≤ total S n R*period E + E.finish
  rw [← Nat.add_assoc,← Nat.add_assoc,← Nat.succ_mul]
  apply Nat.add_le_add_right
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ small) _).trans ?_
  rw [← Nat.add_mul,add]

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
    (H.read c j) (fits I f n h _) t l

include H in
theorem live (b : Bits (coins I f n w)) (x : Bits (pairWidth F n)) :
    ((((model hw feed b).run Q.circuit.initial).map Prod.fst) (some x)).toReal =
      V19FlowProofPlan.probability (run E hw feed b) (budget E) (some x) 0 := by
  unfold run model dispatch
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
end OwfCommit.V19ResponderProofEngine

