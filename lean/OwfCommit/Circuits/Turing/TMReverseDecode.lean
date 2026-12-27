import OwfCommit.Circuits.Turing.TMReversePacket
import Mathlib.Data.Fintype.Prod

/-!
# A finite-state output decoder

Before the first zero, suppress every emitted bit. Thereafter pass through
the entire suffix. If a delimiter never arrives, reject. The decoder
requires one extra control bit, no additional tapes and no extra steps.
-/
namespace OwfCommit.CircuitTMReverse

def payload : Word → Option Word
  | [] => none
  | true :: w => payload w
  | false :: w => some w

@[simp] theorem payload_packet (k : ℕ) (w : Word) :
    payload (packet k w) = some w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show packet (k+1) w = true::packet k w by
        simp only [packet,List.replicate_succ,List.cons_append],payload]
    exact ih

variable {T Q : Type}

def pass (raw : Bool) (b : Option Bool) : Bool := raw || b == some false

def relay (raw : Bool) (b : Option Bool) : Option Bool := if raw then b else none

def decodeInstruction (raw : Bool) : Instruction T Q → Instruction T (Q × Bool)
  | .halt ok => .halt (ok && raw)
  | .move q s m b => .move (q,pass raw b) s m (relay raw b)

def decodeConfig (raw : Bool) (x : Config T Q) : Config T (Q × Bool) :=
  ⟨(x.state,raw),x.cells⟩

def decodeEvent (raw : Bool) : Event T Q → Event T (Q × Bool)
  | .stop ok => .stop (ok && raw)
  | .next x b => .next (decodeConfig (pass raw b) x) (relay raw b)

def decodeHalt (raw : Bool) (h : Halt) : Halt :=
  ⟨if raw then h.output else h.output.bind payload,h.steps⟩

theorem decode_stop (raw ok : Bool) :
    decodeHalt raw (Halt.finish ok) = Halt.finish (ok && raw) := by
  cases raw <;> cases ok <;> rfl

theorem decode_next (raw : Bool) (b : Option Bool) (h : Halt) :
    decodeHalt raw (Halt.prepend b h) =
      Halt.prepend (relay raw b) (decodeHalt (pass raw b) h) := by
  rcases h with ⟨v,t⟩
  rcases b with _|(_|_) <;> cases raw <;> cases v <;> try rfl
  all_goals
    rename_i w
    change (⟨payload w,t+1⟩ : Halt) = Halt.prepend none ⟨payload w,t⟩
    rw [silent]

variable (A : TM T Q)

def decoded : TM T (Q × Bool) where
  tracks := A.tracks
  states := by let _ := A.states; infer_instance
  eqTrack := A.eqTrack
  input := A.input
  initial := (A.initial,false)
  table q v := decodeInstruction q.2 (A.table q.1 v)

theorem decoded_step (raw : Bool) (x : Config T Q) :
    (decoded A).step (decodeConfig raw x) = decodeEvent raw (A.step x) := by
  have select : (decoded A).table (decodeConfig raw x).state (decodeConfig raw x).read =
      decodeInstruction raw (A.table x.state x.read) := rfl
  rw [TM.step,select,TM.step]
  cases A.table x.state x.read <;> rfl

theorem decoded_exec (raw : Bool) {x : Config T Q} {h : Halt} (run : A.Executes x h) :
    (decoded A).Executes (decodeConfig raw x) (decodeHalt raw h) := by
  induction run generalizing raw with
  | stop done =>
    rw [decode_stop]
    exact .stop (by rw [decoded_step,done]; rfl)
  | next step _ ih =>
    rw [decode_next]
    exact .next (by rw [decoded_step,step]; rfl) (ih _)

theorem decoded_single {w v : Word} {cost : ℕ}
    (run : A.halts (A.single w) ⟨some v,cost⟩) :
    (decoded A).halts ((decoded A).single w) ⟨payload v,cost⟩ :=
  decoded_exec A false run

end OwfCommit.CircuitTMReverse
