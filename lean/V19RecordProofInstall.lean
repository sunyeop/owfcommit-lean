import V19RecordProofCut
import V19RecordProofMachine
import V19ResponderProofRoutines

/-! Install all four local measurements at the public clocks of the
registered responder. Each component and public input reuses the same
routines and the same size bounds. -/
namespace OwfCommit.V19RecordProofLocal

open V19PublicKey (Index)
open V19ResponderProofFlow (size message)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19TargetProofSchedule (Num)
open V19TargetProofRequest (cutoff)
open V19RecordProofNative (Pieces)
open V19RecordProofSetup (installed)
open V19ResponderProofRoutines (Domain precision memory embedding Installation)
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofMul
open V19PublicTheorem (protocol)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] V19Grid.schedule V19Abort.rule

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family}
    (I : Index F) (f : FunctionFamily d) (q : ℕ+) (a : Request interpreter)
    {N : ℕ} (large : cutoff I f ≤ N)

local notation "M" => Domain I N
local notation "G" => V19ResponderProofRoutines.source I f a large
local notation "b" => precision (d := d) I q a
local notation "Q" => (fun x => installed (G x) (b x))
local notation "P" => (fun x => (protocol I.wire f).rounds (size x))

variable {j g k l z floor : Domain I N → ℕ}

theorem clock {X : Type} {r : X → ℕ} {u : X → V19StackProofCode.Word} {T l z : X → ℕ}
    (fit : V19RoutineProofCalc.Fits r u) (t : Num r u T) (L : Num r u l) (Z : Num r u z) :
    Num r u (fun x => ticks (T x) (l x) (z x)) :=
  let one := number fit 1
  plus fit one (plus fit one (plus fit (times fit t (plus fit L (plus fit one Z))) L))

def install (input : V19RoutineProofCalc.Fits (@size _ N : M → ℕ) message)
    (left : Num size message j) (right : Num size message g)
    (fits : ∀ x : M, floor x ≤ k x) (space : ∀ x : M, V19RecordProofLocal.Fits (G x) (b x) (k x))
    (A : ∀ x : M, Measurements (G x) (b x) (memory I a x (j x) (g x)) (k x) (l x) (z x))
    (laws : ∀ x : M, Laws (G x) (b x) (embedding I f a large x (j x) (g x)) (A x))
    (H : Uniform G A (fun _ => id) size message) :
    Installation I f q a large floor where
  j := j
  g := g
  k := k
  s := fun x => ticks (Q x).T (l x) (z x)
  l := l
  z := z
  left := left
  right := right
  width := H.width
  pre := clock input H.stops H.estimateTime H.operationTime
  estimate := H.estimateTime
  repair := H.operationTime
  fits := fits
  machines x := assemble (G x) (b x) (A x) (space x)
  operational x := operational (G x) (b x) (embedding I f a large x (j x) (g x)) (A x) (space x) (laws x)
  gauges p c access _ send := gauges (N := P) G A (fun _ => id) space H p c access send

end
end OwfCommit.V19RecordProofLocal
