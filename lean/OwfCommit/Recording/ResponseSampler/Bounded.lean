import OwfCommit.Recording.ResponseSampler.Safe
import OwfCommit.Recording.ResponseSampler.Engine

/-! Terminal costs only have to fit for records actually produced by the measured controller. -/
namespace OwfCommit.ResponseSamplerBounded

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
open ResponseSamplerEngine
open ResponseSamplerSafe (Safe Pending)
open ResponseSamplerSpace (Valid)
open ResponseSamplerCodec (Codec)
open ResponseSamplerLocal (bounded_constant bounded_map bounded_bind bounded_bind_of_output)
open ResponseSamplerSequence (beginAt)
open ResponseSamplerPost (post)
open ResponseSamplerDriver (Record)
open KeyInjection (inject layout Tape)



variable {d : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}
    {n p k : ℕ} {h : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool}
    {Q : PublicModel.Recorder I f n h sign} (E : Engine Q p k)

local notation "S" => ProtocolGrid.schedule I.wire f
local notation "R" => ExchangeGrammar.rule I.wire f
local notation "J" => Component I f n
local notation "T" => Repetition I f n

structure BoundedEngine : Prop where
  start : Bounded E.setup E.start
  limits : ∀ c, ∃ (a : Codec Q.circuit (Lists Q)) (b : ℕ),
    Safe (driver Q c E.operations) a S R n b ∧
    ∀ j tape x entry z, Valid a R n b (total S n R) (some z) →
      Bounded (E.terminal c j tape x entry z.1 z.2.1) E.finish

variable {E} (B : BoundedEngine E) {w : ℕ} (hw : Q.W = 2^w) (feed : Choose F n)
include B

theorem pathBounded (c : J) (j : T) (t : Tape S n) (l : Bits w) :
    Bounded (path E hw feed c j t l) (duration E c j) := by
  obtain ⟨a,b,safe,C⟩ := B.limits c
  let i := copy I f n c j
  let active := PrivateStopping.componentActive S n c
  let rest := (layout S n i t).2
  let m := projected Q c (data Q c).initial
  let P := driver Q c E.operations
  have ok := fits I f n h i
  have start := ResponseSamplerSafe.setup safe (pick hw) active i rest ok m

  let next := ResponseSamplerClose.continued P I f n w R i rest (pick hw) active
    (table hw) (fun _ => false) (E.terminal c j) feed (PermutationDecoder.binary _ l)
  refine bounded_bind_of_output (s := postTime P S n R i + E.finish) _ _
    (fun o => o.elim (constant none) next) start ?_
  intro g _
  cases eq : (beginAt P S n R (pick hw) active i rest m).output g with
  | none => exact bounded_constant _ _
  | some z =>
    have good := ResponseSamplerSafe.pending safe (pick hw) active i rest m eq
    let entry := table hw z.2.2.2 i (PermutationDecoder.binary _ l)
    let x := entry.getD (fun _ => false)
    let key := KeyInjection.send I f n (feed x)
    let tape := inject S n i key rest
    obtain ⟨bound,valid⟩ := ResponseSamplerSafe.after safe (pick hw) active i rest ok key good
    let last := fun y : Record Q.circuit (Lists Q) => E.terminal c j tape x entry y.1 y.2.1
    change Bounded (bind (post P S n R (pick hw) active i key rest z)
      (postTime P S n R i) (fun o => o.elim (constant none) last)) _
    apply bounded_bind_of_output _ _ _ bound
    intro v _
    cases out : (post P S n R (pick hw) active i key rest z).output v with
    | none => exact bounded_constant _ _
    | some y =>
      have live := valid v
      rw [out] at live
      exact C j tape x entry y live

theorem bounded (b : Bits (coins I f n w)) : Bounded (run E hw feed b) (budget E) := by
  unfold ResponseSamplerEngine.run
  dsimp only
  cases decode I f n (splitTape (PooledInverterSynthesis.width I f n) _ b).1 with
  | none => exact bounded_constant _ _
  | some z =>
    let a := (splitTape (PooledInverterSynthesis.width I f n) _ b).2
    let u := splitTape ((S).copies.receiverCoins n) w a
    have path := pathBounded B hw feed z.1 z.2 u.1 u.2
    have pad := ResponseSamplerMass.bounded_pad (duration_le E z.1 z.2) path
    exact bounded_bind _ _ (fun _ => padTo (ResponseSamplerEngine.path E hw feed z.1 z.2 u.1 u.2)
      (duration E z.1 z.2)) B.start (fun _ => pad)


end
end OwfCommit.ResponseSamplerBounded
