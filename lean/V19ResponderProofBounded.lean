import V19ResponderProofSafe
import V19ResponderProofEngine

/-! Terminal costs only have to fit for records actually produced by the measured controller. -/
namespace OwfCommit.V19ResponderProofBounded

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
open V19ResponderProofEngine
open V19ResponderProofSafe (Safe Pending)
open V19ResponderProofSpace (Valid)
open V19ResponderProofCodec (Codec)
open V19ResponderProofLocal (bounded_constant bounded_map bounded_bind bounded_bind_of_output)
open V19ResponderProofSequence (beginAt)
open V19ResponderProofPost (post)
open V19ResponderProofDriver (Record)
open V19KeyInjection (inject layout Tape)



variable {d : ℕ → ℕ} {F : Family} {I : Index F} {f : FunctionFamily d}
    {n p k : ℕ} {h : (V19Grid.schedule I.wire f).normal n = true} {sign : Bool}
    {Q : V19PublicModel.Recorder I f n h sign} (E : Engine Q p k)

local notation "S" => V19Grid.schedule I.wire f
local notation "R" => V19Abort.rule I.wire f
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
  let active := V19PrivateStopping.componentActive S n c
  let rest := (layout S n i t).2
  let m := projected Q c (data Q c).initial
  let P := driver Q c E.operations
  have ok := fits I f n h i
  have start := V19ResponderProofSafe.setup safe (pick hw) active i rest ok m

  let next := V19ResponderProofClose.continued P I f n w R i rest (pick hw) active
    (table hw) (fun _ => false) (E.terminal c j) feed (PermutationDecoder.binary _ l)
  refine bounded_bind_of_output (s := postTime P S n R i + E.finish) _ _
    (fun o => o.elim (constant none) next) start ?_
  intro g _
  cases eq : (beginAt P S n R (pick hw) active i rest m).output g with
  | none => exact bounded_constant _ _
  | some z =>
    have good := V19ResponderProofSafe.pending safe (pick hw) active i rest m eq
    let entry := table hw z.2.2.2 i (PermutationDecoder.binary _ l)
    let x := entry.getD (fun _ => false)
    let key := V19KeyInjection.send I f n (feed x)
    let tape := inject S n i key rest
    obtain ⟨bound,valid⟩ := V19ResponderProofSafe.after safe (pick hw) active i rest ok key good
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
  unfold V19ResponderProofEngine.run
  dsimp only
  cases decode I f n (splitTape (V19PooledInverterSynthesis.width I f n) _ b).1 with
  | none => exact bounded_constant _ _
  | some z =>
    let a := (splitTape (V19PooledInverterSynthesis.width I f n) _ b).2
    let u := splitTape ((S).copies.receiverCoins n) w a
    have path := pathBounded B hw feed z.1 z.2 u.1 u.2
    have pad := V19ResponderProofMass.bounded_pad (duration_le E z.1 z.2) path
    exact bounded_bind _ _ (fun _ => padTo (V19ResponderProofEngine.path E hw feed z.1 z.2 u.1 u.2)
      (duration E z.1 z.2)) B.start (fun _ => pad)


end
end OwfCommit.V19ResponderProofBounded
