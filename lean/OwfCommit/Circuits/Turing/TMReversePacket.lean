import OwfCommit.Circuits.Turing.TMReverseClock

/-!
# Loading a unary clock and its payload from one tape

The initial word consists of a block of ones, a zero, then an arbitrary
payload. The new start state transfers the ones to the clock tape in
reverse order while erasing the prefix. On the delimiter it positions
both heads at their first symbols and starts the timed machine.
-/
namespace OwfCommit.CircuitTMReverse

variable {T Q : Type}

def activated (x : Config T Q) : Config T (Option Q) := ⟨some x.state,x.cells⟩

def activate : Instruction T Q → Instruction T (Option Q)
  | .halt ok => .halt ok
  | .move q s m bit => .move (some q) s m bit

def activatedEvent : Event T Q → Event T (Option Q)
  | .stop ok => .stop ok
  | .next x bit => .next (activated x) bit

/-- The head is one blank cell to the left of the growing block of marks. -/
def before (k : ℕ) := update (marks k) (marks k 0) .left

theorem before_zero : before 0 = load [] := by
  unfold before
  rw [move_old]
  funext j
  simp [marks,load]

theorem add_mark (k : ℕ) : update (before k) (some true) .left = before (k+1) := by
  have written : update (before k) (some true) .stay = marks (k+1) := by
    simp only [marks,List.replicate_succ,before,push]
  rw [show before (k+1) = update (marks (k+1)) (marks (k+1) 0) .left from rfl,
      move_old,← written]
  funext j
  simp [update,Motion.shift]
  rfl

theorem finish_marks (k : ℕ) : update (before k) none .right = marks k := by
  unfold before
  rw [move_old]
  funext j
  by_cases h : j + 1 = 0
  · have hj : j = -1 := by omega
    subst j
    rfl
  · simp [update,Motion.shift,h]

def packet (k : ℕ) (w : Word) : Word := List.replicate k true ++ false :: w

variable (A : TM T Q) (charge : Q → Bool)

def prefixed : TM (Option T) (Option Q) where
  tracks := (timed A charge).tracks
  states := by let _ := A.states; infer_instance
  eqTrack := (timed A charge).eqTrack
  input := some A.input
  initial := none
  table q v :=
    match q with
    | some p => activate ((timed A charge).table p v)
    | none =>
      match v (some A.input) with
      | none => .halt false
      | some b =>
        .move (if b then none else some A.initial)
          (extend (fun _ => none) (if b then some true else none))
          (extend (fun _ => .right) (if b then .left else .right)) none

theorem activated_step (x : Config (Option T) Q) :
    (prefixed A charge).step (activated x) = activatedEvent ((timed A charge).step x) := by
  have select : (prefixed A charge).table (activated x).state (activated x).read =
      activate ((timed A charge).table x.state x.read) := rfl
  rw [TM.step,select,TM.step]
  cases (timed A charge).table x.state x.read <;> rfl

theorem activated_exec {x : Config (Option T) Q} {h : Halt}
    (run : (timed A charge).Executes x h) : (prefixed A charge).Executes (activated x) h := by
  induction run with
  | stop done => exact .stop (by rw [activated_step,done]; rfl)
  | next step _ ih => exact .next (by rw [activated_step,step]; rfl) ih

def scanning (k : ℕ) (w : Word) : Config (Option T) (Option Q) :=
  ⟨none,extend (fun i => load (A.single w i)) (before k)⟩

theorem scan_start (w : Word) :
    (prefixed A charge).start ((prefixed A charge).single w) = scanning A 0 w := by
  let _ := A.eqTrack
  unfold TM.start scanning
  congr 1
  funext i
  cases i with
  | none => simp [extend,TM.single,prefixed,before_zero]
  | some i =>
    by_cases h : i = A.input <;> simp [extend,TM.single,prefixed,h]

theorem scan_payload (w : Word) (b : Bool) (i : T) :
    update (load (A.single (b::w) i)) none .right = load (A.single w i) := by
  by_cases h : i = A.input
  · simp [TM.single,h,pop]
  · simp [TM.single,h]
    funext j
    simp [load,update]

theorem scan_read (k : ℕ) (b : Bool) (w : Word) :
    (scanning A k (b::w)).read (some A.input) = some b := by
  simp [scanning,Config.read,extend,TM.single]

theorem scan_mark (k : ℕ) (w : Word) :
    (prefixed A charge).step (scanning A k (true::w)) =
      .next (scanning A (k+1) w) none := by
  simp only [TM.step,prefixed,show (scanning A k (true::w)).state = none from rfl,
    scan_read,ite_true]
  unfold scanning
  congr 2
  funext i
  cases i with
  | none => exact add_mark k
  | some i => exact scan_payload A w true i

theorem scan_end (k : ℕ) (w : Word) :
    (prefixed A charge).step (scanning A k (false::w)) =
      .next (activated ((timed A charge).start
        (extend (A.single w) (List.replicate k true)))) none := by
  simp only [TM.step,prefixed,show (scanning A k (false::w)).state = none from rfl,
    scan_read,Bool.false_eq_true,ite_false]
  unfold activated TM.start
  congr 2
  funext i
  cases i with
  | none => exact finish_marks k
  | some i => exact scan_payload A w false i

theorem silent (v : Option Word) (cost : ℕ) :
    Halt.prepend none ⟨v,cost⟩ = ⟨v,cost+1⟩ := by cases v <;> rfl

theorem scan_exec (w : Word) (k t : ℕ) {v : Option Word} {cost : ℕ}
    (run : (timed A charge).halts (extend (A.single w) (List.replicate (k+t) true))
      ⟨v,cost⟩) :
    (prefixed A charge).Executes (scanning A k (packet t w)) ⟨v,cost+t+1⟩ := by
  induction t generalizing k with
  | zero =>
    rw [← silent]
    exact .next (scan_end A charge k w) (activated_exec A charge run)
  | succ t ih =>
    rw [show k+(t+1) = (k+1)+t by omega] at run
    rw [show packet (t+1) w = true::packet t w by
          simp only [packet,List.replicate_succ,List.cons_append],
        show cost+(t+1)+1 = cost+t+1+1 by omega,← silent]
    exact .next (scan_mark A charge k (packet t w)) (ih (k+1) run)

theorem packet_exec (w : Word) (k : ℕ) {v : Option Word} {cost : ℕ}
    (run : (timed A charge).halts (extend (A.single w) (List.replicate k true))
      ⟨v,cost⟩) :
    (prefixed A charge).halts ((prefixed A charge).single (packet k w)) ⟨v,cost+k+1⟩ := by
  rw [TM.halts,scan_start]
  exact scan_exec A charge w 0 k (by simpa using run)

end OwfCommit.CircuitTMReverse
