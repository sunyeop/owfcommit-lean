import OwfCommit.Circuits.MeasuredPrograms.Local
import OwfCommit.Arguments.Initialization.Channel
import OwfCommit.Model.SenderMachine

/-! One measured step for each native sender operation. The history
width can be any common upper bound for the gate machine's clock. -/
namespace OwfCommit.SenderCircuitPlan

open ClassicalInteraction Matrix
open MeasuredProgramPlan (Plan Bounded eval)
open MeasuredProgramLocal (action)
open SenderMachine (Program Query operation observer source memory interpreter)
open NPRowCodec (encodeNat)
open SharedOpening (decodeReport observe)
open RoundSchedulePlan (pad)
open FiniteGateSet (basis)
open GateStreamPaddingOpening (load adaptive_eq)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable (A : Program) (n k : ℕ)

def initial : Plan Unit (memory A n) k :=
  action k (source A n).word (fun _ => ())

def send (j : ℕ) (t : Transcript) (c : Message) :
    Plan (Option (Message × Message)) (memory A n) k :=
  let v := operation A n (.send n j t c)
  action k v.1 fun b =>
    decodeReport (observe (observer A) n (v.2 ++ encodeNat (basis v.1.env b).val)).val

def prepare (t : Transcript) (c : Message) : Plan Unit (memory A n) k :=
  action k (operation A n (.prepare n t c)).1 (fun _ => ())

def read (t : Transcript) (c : Message) : Plan Bool (memory A n) k :=
  let v := operation A n (.read n t c)
  action k v.1 fun b =>
    (observe (observer A) n (v.2 ++ encodeNat (basis v.1.env b).val)).val.headD false

theorem clean (q : Query) (i : Fin (memory A n)) :
    (operation A n q).1.blank i = finProdFinEquiv (i,0) := by
  unfold operation
  rw [adaptive_eq]
  cases load A n (memory A n) q.encode with
  | none => rfl
  | some v => exact v.word_blank i

theorem reported (P : BitProtocol) (j : ℕ) (t : Transcript) (c : Message)
    (h : List (Bits k)) :
    (send A n k j t c).output h =
      let v := operation A n (.send n j t c)
      ((interpreter.circuit P A n).send j t c).report
        (basis v.1.env (pad v.1.env (h.headD (fun _ => false)))) := rfl

theorem lengths (P : BitProtocol) (j : ℕ) (t : Transcript) (c : Message)
    (h : List (Bits k)) {m next : Message}
    (e : (send A n k j t c).output h = some (m,next)) :
    m.length ≤ (observer A).fuel n ∧ next.length ≤ (observer A).fuel n :=
  SenderMachine.send_lengths P A n j t c
    (basis _ (pad (operation A n (.send n j t c)).1.env (h.headD (fun _ => false)))) e

variable (bound : A.gates.fuel n ≤ k)
include bound

theorem initial_size : (source A n).word.env ≤ k := by
  have s := (SenderMachine.source_size A n).trans bound
  omega

theorem initial_bounded : Bounded (initial A n k) 1 := by
  have s := (SenderMachine.source_size A n).trans bound
  exact MeasuredProgramLocal.bounded k _ _ (ProverInitializationChannel.source_blank A n)
    (initial_size A n k bound) ((Nat.le_add_left _ _).trans s)

theorem fits (q : Query) : (operation A n q).1.env ≤ k :=
  (Nat.le_add_right _ _).trans ((SenderMachine.operation_size A n q).trans bound)

theorem bounded (q : Query) {α : Type} (post : Bits (operation A n q).1.env → α) :
    Bounded (action k (operation A n q).1 post) 1 :=
  MeasuredProgramLocal.bounded k _ _ (clean A n q) (fits A n k bound q)
    ((Nat.le_add_left _ _).trans ((SenderMachine.operation_size A n q).trans bound))

theorem send_bounded (j : ℕ) (t : Transcript) (c : Message) : Bounded (send A n k j t c) 1 :=
  let v := operation A n (.send n j t c)
  bounded A n k bound (.send n j t c) (fun b =>
    decodeReport (observe (observer A) n (v.2 ++ encodeNat (basis v.1.env b).val)).val)

theorem prepare_bounded (t : Transcript) (c : Message) : Bounded (prepare A n k t c) 1 :=
  bounded A n k bound (.prepare n t c) _

theorem read_bounded (t : Transcript) (c : Message) : Bounded (read A n k t c) 1 :=
  let v := operation A n (.read n t c)
  bounded A n k bound (.read n t c) (fun b =>
    (observe (observer A) n (v.2 ++ encodeNat (basis v.1.env b).val)).val.headD false)

end
end OwfCommit.SenderCircuitPlan
