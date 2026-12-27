import OwfCommit.Recording.ResponseSampler.Mass
import OwfCommit.Recording.ResponseSampler.Close
import OwfCommit.Recording.ResponseSampler.Packed
import OwfCommit.Recording.Controller.Driver

/-! Assemble each public clock operation into an exact measured plan with a common duration across all selector branches. -/
namespace OwfCommit.ResponseSamplerEngine

open ClassicalInteraction NativeSenderOpening MeasuredProgramPlan
open NativeTargetHash PublicHashKey
open ResponseSamplerDriver (Ready)
open ResponseSamplerClose (Output full ticks full_final)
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

variable {d : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}
    {n p k : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
    (Q : PublicModel.Recorder I f n h sign)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "J" => Component I f n
local notation "T" => Repetition I f n

abbrev copy (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (c : Component I f n) (j : Repetition I f n) :=
  MarkedDecomposition.componentCopies (ProtocolGrid.schedule I.wire f) n c j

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

abbrev terminal (Q : PublicModel.Recorder I f n h sign) (c : J) (j : T) :=
  UniformCollisionReadout.terminalCode I f Q.circuit R n (copy I f n c j) Q.reflects sign
    (OwfCommit.PublicModel.positive I f h)
    ⟨0,OwfCommit.TrialDilation.memory_positive Q.circuit⟩

structure Faithful where
  operation : ∀ c, Ready (driver Q c E.operations) (data Q c) (projected Q c) (total S n R)
  seed : ∀ c, Starts ((operation c).rel 0) Q.circuit.initial E.setup E.start
  read : ∀ c j t x a v b, Final ((operation c).rel (total S n R))
    (E.terminal c j t x a v b) E.finish (terminal Q c j t x a v b)

variable {w : ℕ} (hw : Q.W = 2^w) (feed : Choose F n)

abbrev table (a : Lists Q) (i : Fin ((S).copies.count n)) (l : Fin (2^w)) :=
  a i (Fin.cast hw.symm l)

abbrev pick (i : Fin ((S).copies.count n)) (t : Transcript) (m : Message) (a : Lists Q) :=
  PreKeyRecorder.choose I f n i t m (table hw a)

abbrev duration (c : J) (j : T) :=
  ticks (driver Q c E.operations) I f n R (copy I f n c j) E.finish


def path (c : J) (j : T) (t : KeyInjection.Tape S n) (l : Bits w) :=
  let i := copy I f n c j
  let z := (KeyInjection.layout S n i t).2
  full (driver Q c E.operations) I f n w R i z (pick hw)
    (PrivateStopping.componentActive S n c) (table hw) (fun _ => false)
    (E.terminal c j) feed (PermutationDecoder.binary _ l) (projected Q c (data Q c).initial)

def prepared (c : J) (j : T) (t : KeyInjection.Tape S n) (l : Bits w) :=
  bind E.setup E.start fun _ => padTo (path E hw feed c j t l) (duration E c j)

def run (b : Bits (coins I f n w)) : Plan (Option (Bits (pairWidth F n))) (2^p) k :=
  let parts := splitTape (PooledInverterSynthesis.width I f n) _ b
  let fields := splitTape ((S).copies.receiverCoins n) w parts.2
  (decode I f n parts.1).elim (constant none) fun z => prepared E hw feed z.1 z.2 fields.1 fields.2

abbrev model (b : Bits (coins I f n w)) :=
  dispatch I f Q.circuit R n w (data Q)
    (fun c m => table hw (projected Q c m)) (fun _ => false) Q.reflects sign
    (OwfCommit.PublicModel.positive I f h)
    ⟨0,OwfCommit.TrialDilation.memory_positive Q.circuit⟩ feed b

theorem law :
    joint (UniformCollisionPublic.heavyCode Q w hw) feed =
      (PMF.uniformOfFintype (Bits (coins I f n w))).bind fun b =>
        ((model hw feed b).run Q.circuit.initial).map Prod.fst :=
  draw I f Q.circuit R n w (data Q)
    (fun c m => table hw (projected Q c m)) (fun _ => false) Q.reflects sign
    (OwfCommit.PublicModel.positive I f h)
    ⟨0,OwfCommit.TrialDilation.memory_positive Q.circuit⟩ feed

theorem fits (I : Index F) (f : FunctionFamily d) (n : ℕ)
    (normal : (ProtocolGrid.schedule I.wire f).normal n = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) :
    offset (ProtocolGrid.schedule I.wire f) n i ≤
      total (ProtocolGrid.schedule I.wire f) n (ExchangeGrammar.rule I.wire f) :=
  OwfCommit.OrderedArrival.answer_fits (ProtocolGrid.schedule I.wire f) n
    (ExchangeGrammar.rule I.wire f) i normal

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
theorem path_final (c : J) (j : T) (t : KeyInjection.Tape S n) (l : Bits w) :
    Final ((H.operation c).rel 0) (path E hw feed c j t l) (duration E c j)
      (ResponseSamplerNested.atCopy I f Q.circuit R n w (data Q)
        (fun a m => table hw (projected Q a m)) (fun _ => false) Q.reflects sign
        (OwfCommit.PublicModel.positive I f h)
        ⟨0,OwfCommit.TrialDilation.memory_positive Q.circuit⟩ feed c j t l) :=
  full_final (driver Q c E.operations) I f n w R (copy I f n c j) (pick hw)
    (PrivateStopping.componentActive S n c) (table hw) (fun _ => false) (E.terminal c j)
    E.finish feed (data Q c) (projected Q c) (terminal Q c j) (H.operation c)
    (H.read c j) (fits I f n h _) t l

include H in
theorem live (b : Bits (coins I f n w)) (x : Bits (pairWidth F n)) :
    ((((model hw feed b).run Q.circuit.initial).map Prod.fst) (some x)).toReal =
      MeasuredProgramPlan.probability (run E hw feed b) (budget E) (some x) 0 := by
  unfold run model dispatch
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
end OwfCommit.ResponseSamplerEngine
