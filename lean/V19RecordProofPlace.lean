import V19RecordProofEval
import V19RecordProofShort
import V19RecordProofInstall
import V19ResponderProofPlacement

/-! The measured controller uses clamped inputs everywhere and the
identity on actual reachable prefixes. -/
namespace OwfCommit.V19RecordProofPlacement

open V19RecordProofGuard (Covers Cells ShortUniform Laws run unrestricted operational)
open V19RecordProofLocal (ticks assemble clock gauges)
open V19ResponderProofPlacement (Installation)
open V19PublicKey (Index)
open V19ResponderProofFlow (size message)
open V19UniformCollisionRegistration (Request)
open V19UniformSender (interpreter)
open V19TargetProofSchedule (Num)
open V19TargetProofRequest (cutoff)
open V19RecordProofNative (Pieces)
open V19RecordProofSetup (installed)
open V19ResponderProofRoutines (Domain precision memory embedding)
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

variable {j g k l z floor L : Domain I N → ℕ}

def install (input : V19RoutineProofCalc.Fits (@size _ N : M → ℕ) message)
    (left : Num size message j) (right : Num size message g)
    (fits : ∀ x : M, floor x ≤ k x) (space : ∀ x : M, V19RecordProofLocal.Fits (G x) (b x) (k x))
    (cover : ∀ x : M, Covers (G x) id (L x))
    (A : ∀ x : M, Cells (G x) (b x) id (L x) (memory I a x (j x) (g x)) (k x) (l x) (z x))
    (laws : ∀ x : M, Laws (G x) (b x) (embedding I f a large x (j x) (g x)) id (L x) (A x))
    (H : ShortUniform G (fun _ => id) L A size message) :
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
  machines x := assemble (G x) (b x) (run (G x) (b x) id (L x) (by exact Nat.zero_le _) (A x)) (space x)
  operational x := operational (G x) (b x) (embedding I f a large x (j x) (g x))
      id (L x) (A x) (by exact Nat.zero_le _) (space x) (cover x) (laws x)
  gauges p c access _ send := gauges (N := P) G
      (fun x => run (G x) (b x) id (L x) (by exact Nat.zero_le _) (A x))
      (fun _ => id) space
      (unrestricted G (fun _ => id) L A (fun _ => by exact Nat.zero_le _) H) p c access send

end
end OwfCommit.V19RecordProofPlacement
