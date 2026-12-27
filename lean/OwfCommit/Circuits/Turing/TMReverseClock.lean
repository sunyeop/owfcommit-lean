import OwfCommit.Circuits.Turing.TMReverseTape
import Mathlib.Data.Fintype.Option

/-!
# A physical countdown tape

The extra head reads one unary mark at selected control states. A missing
mark causes a rejecting halt, even if the underlying table would halt
successfully at that very state. No arithmetic on the remaining count
occurs in the transition table.
-/
namespace OwfCommit.CircuitTMReverse

variable {T Q X : Type}

def extend (a : T → X) (outside : X) : Option T → X
  | none => outside
  | some i => a i

def addHead (spend : Bool) (seen : Symbol) :
    Instruction T Q → Instruction (Option T) Q
  | .halt ok => .halt ok
  | .move q s m bit => .move q (extend s (if spend then none else seen))
      (extend m (if spend then .right else .stay)) bit

def timed (A : TM T Q) (check : Q → Bool) : TM (Option T) Q where
  tracks := by let _ := A.tracks; infer_instance
  states := A.states
  eqTrack := by let _ := A.eqTrack; infer_instance
  input := some A.input
  initial := A.initial
  table q v :=
    if check q && !(v none).isSome then .halt false
    else addHead (check q) (v none) (A.table q (fun i => v (some i)))

def marks (k : ℕ) : Tape := load (List.replicate k true)

def attach (x : Config T Q) (k : ℕ) : Config (Option T) Q :=
  ⟨x.state,extend x.cells (marks k)⟩

def after (k : ℕ) : Event T Q → Event (Option T) Q
  | .stop ok => .stop ok
  | .next x bit => .next (attach x k) bit

theorem erase_mark (k : ℕ) : update (marks (k+1)) none .right = marks k := by
  unfold marks
  rw [List.replicate_succ,pop]

variable (A : TM T Q) (check : Q → Bool) (x : Config T Q)

theorem exhausted (charge : check x.state = true) :
    (timed A check).step (attach x 0) = .stop false := by
  simp [TM.step,timed,attach,Config.read,extend,marks,charge]

private theorem update_tapes (k j : ℕ) (s : T → Symbol) (m : T → Motion)
    (saved : update (marks k) (if check x.state then none else marks k 0)
      (if check x.state then .right else .stay) = marks j) :
    (fun i => update ((attach x k).cells i)
      (extend s (if check x.state then none else marks k 0) i)
      (extend m (if check x.state then .right else .stay) i)) =
      extend (fun i => update (x.cells i) (s i) (m i)) (marks j) := by
  funext i
  cases i with
  | none => exact saved
  | some i => rfl

private theorem step_timed (k j : ℕ)
    (allowed : (check x.state && !(marks k 0).isSome) = false)
    (saved : update (marks k) (if check x.state then none else marks k 0)
      (if check x.state then .right else .stay) = marks j) :
    (timed A check).step (attach x k) = after j (A.step x) := by
  have select : (timed A check).table (attach x k).state (attach x k).read =
      addHead (check x.state) (marks k 0) (A.table x.state x.read) := by
    change (if check x.state && !(marks k 0).isSome then .halt false else
      addHead (check x.state) (marks k 0) (A.table x.state x.read)) = _
    rw [allowed]
    rfl
  rw [TM.step,select,TM.step]
  cases h : A.table x.state x.read with
  | halt => rfl
  | move q s m bit =>
    simp only [addHead,after,update_tapes check x k j s m saved]
    rfl

theorem consume (k : ℕ) (charge : check x.state = true) :
    (timed A check).step (attach x (k+1)) = after k (A.step x) := by
  apply step_timed
  · simp [marks,List.replicate_succ]
  · simpa only [charge,ite_true] using erase_mark k

theorem preserve (k : ℕ) (skip : check x.state = false) :
    (timed A check).step (attach x k) = after k (A.step x) := by
  apply step_timed <;> simp [skip]

end OwfCommit.CircuitTMReverse
