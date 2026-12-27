import OwfCommit.Recording.ResponseSampler.Routines
import OwfCommit.Recording.Controller.Restricted

/-! Uniform placement of source and root routines with local correctness on reachable contexts. -/
namespace OwfCommit.ResponseSamplerPlacement

open PublicHashKey (Index)
open ResponseSamplerFlow (Case size message)
open ResponseSamplerTrial (supplied)
open UniformCollisionRegistration (Request)
open SenderMachine (interpreter)
open TargetReductionSchedule (Num)
open TargetReductionRequest (cutoff normal)
open RecorderControllerConcrete (parameters)
open RecorderControllerNative (Routines Pieces)
open RecorderControllerRestricted (Operational)
open RecorderControllerGauges (Gauges)
open ResponseSamplerData (Access)
open PooledInverterInstrument (Component)
open StackProgramCode (Word)
open TrialSubspace (Run)
open PublicTheorem (protocol)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] ProtocolGrid.schedule ExchangeGrammar.rule
open ResponseSamplerRoutines (Domain source precision memory embedding)


variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N)


structure Installation (floor : Domain I N → ℕ) where
  j : Domain I N → ℕ
  g : Domain I N → ℕ
  k : Domain I N → ℕ
  s : Domain I N → ℕ
  l : Domain I N → ℕ
  z : Domain I N → ℕ
  left : Num size message j
  right : Num size message g
  width : Num size message k
  pre : Num size message s
  estimate : Num size message l
  repair : Num size message z
  fits : ∀ x, floor x ≤ k x
  machines : ∀ x, Routines (source I f a large x) (precision (d := d) I q a x)
    (memory I a x (j x) (g x)) (k x) (s x) (l x) (z x)
  operational : ∀ x c, Operational (source I f a large x) (precision (d := d) I q a x)
    (embedding I f a large x (j x) (g x)) (machines x) c
  gauges : ∀ {Y : Type} {r : Y → ℕ} {u : Y → Word} (p : Y → Domain I N)
    (c : ∀ y, Component I f (size (p y))),
    Access size message r u p → Num r u (fun y => (c y).val) →
    ∀ (send : ∀ y, ℕ → Transcript → Message →
        Run (Option (Message × Message)) (2^memory I a (p y) (j (p y)) (g (p y))) (k (p y)) 1),
    Gauges (fun y => source I f a large (p y)) c
      (fun y => (⟨machines (p y),send y⟩ : Pieces (source I f a large (p y))
        (precision (d := d) I q a (p y)) (memory I a (p y) (j (p y)) (g (p y)))
        (k (p y)) (s (p y)) 1 (l (p y)) (z (p y))))
      (fun _ => id) r u (fun y => (protocol I.wire f).rounds (size (p y)))

def Available : Prop :=
  ∃ N : ℕ, ∃ large : cutoff I f ≤ N, ∀ floor : Domain I N → ℕ, Num size message floor →
    Nonempty (Installation I f q a large floor)


end
end OwfCommit.ResponseSamplerPlacement
