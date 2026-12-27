import OwfCommit.Circuits.Turing.TMPlay

/-! A clock-exact grouping of physical instructions. The invariant splits
the right side of the Turing tape into an encoded prefix and an untagged,
possibly empty, original suffix. -/
namespace OwfCommit.CircuitTM.Lower

open StackProgramCode
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable (G : Generator)

def encode : List Symbol → Word
  | [] => []
  | s::rest => s.isSome :: s.getD false :: encode rest

def tape (l r : List Symbol) (w : Word) : Tape := ⟨l,r ++ w.map some⟩

def memory (l r : List Symbol) (w : Word) : Bank Stack := bank w (encode l) (encode r)

private theorem fetch_raw (k : ℕ) (q : State G) (l : List Symbol) (w : Word) :
    play G (k+2) (some (entry G q)) (memory l [] w) =
      play G k (dispatch G q w.head?) (memory l [] w.tail) := by
  cases w <;>
    simp [play,entry,micro,Op.act,memory,encode]

private theorem fetch_written (k : ℕ) (q : State G) (l r : List Symbol) (s : Symbol) (w : Word) :
    play G (k+2) (some (entry G q)) (memory l (s::r) w) =
      play G k (dispatch G q s) (memory l r w) := by
  cases s <;>
    simp [play,entry,micro,Op.act,memory,encode]

theorem fetch (k : ℕ) (q : State G) (l r : List Symbol) (w : Word) :
    ∃ r' w', (tape l r w).right.tail = r' ++ w'.map some ∧
      play G (k+2) (some (entry G q)) (memory l r w) =
        play G k (dispatch G q (tape l r w).read) (memory l r' w') := by
  cases r with
  | nil =>
    refine ⟨[],w.tail,?_,?_⟩
    · cases w <;> rfl
    · rw [fetch_raw]
      cases w <;> rfl
  | cons s r => exact ⟨r,w,rfl,fetch_written G k q l r s w⟩

theorem output_step (k : ℕ) (q : State G) (x : Symbol) (a : Action (State G))
    (taken : G.table q x = some a) (σ : Bank Stack) :
    play G (k+1) (some (2,q,x,none)) σ =
      (play G k (some (3,q,x,none)) σ).map (a.emit.toList ++ ·) := by
  cases emit : a.emit <;> simp [play,micro,taken,execute,emit,Op.act]

theorem write_step (k : ℕ) (q : State G) (x : Symbol) (a : Action (State G))
    (taken : G.table q x = some a) (l r : List Symbol) (w : Word) :
    play G (k+2) (some (3,q,x,none)) (memory l r w) =
      play G k (some (5,q,x,none)) (match a.move with
        | .right => memory (a.write::l) r w
        | _ => memory l (a.write::r) w) := by
  cases dir : a.move <;>
    simp [play,micro,taken,execute,dir,side,Op.act,memory,encode]

theorem left_step (k : ℕ) (q : State G) (x : Symbol) (a : Action (State G))
    (taken : G.table q x = some a) (dir : a.move = .left)
    (l r : List Symbol) (w : Word) :
    play G (k+4) (some (5,q,x,none)) (memory l r w) =
      play G k (some (entry G a.next)) (memory l.tail (l.headD none::r) w) := by
  rcases l with _ | ⟨_ | b,l⟩ <;>
    simp [play,micro,taken,execute,dir,Op.act,memory,encode,List.headD]

theorem skip_step (k : ℕ) (q : State G) (x : Symbol) (a : Action (State G))
    (taken : G.table q x = some a) (dir : a.move ≠ .left) (σ : Bank Stack) :
    play G (k+4) (some (5,q,x,none)) σ =
      play G k (some (entry G a.next)) σ := by
  cases e : a.move with
  | left => exact (dir e).elim
  | _ => simp [play,micro,taken,execute,e,Op.act]

/-- A missing transition halts after exactly two reads and a halt. -/
theorem halted (q : State G) (l r : List Symbol) (w : Word)
    (stop : G.table q (tape l r w).read = none) :
    play G 3 (some (entry G q)) (memory l r w) = some [] := by
  obtain ⟨r',w',_,read⟩ := fetch G 1 q l r w
  rw [read,dispatch,stop]
  rfl

/-- Every nonhalting transition, in all three directions, realizes the
same tape and ordered output with exactly nine instructions consumed. -/
theorem moved (k : ℕ) (q : State G) (l r : List Symbol) (w : Word) (a : Action (State G))
    (taken : G.table q (tape l r w).read = some a) :
    ∃ l' r' w',
      (tape l r w).step a.write a.move = tape l' r' w' ∧
      play G (k+9) (some (entry G q)) (memory l r w) =
        (play G k (some (entry G a.next)) (memory l' r' w')).map (a.emit.toList ++ ·) := by
  obtain ⟨s,u,tail,read⟩ := fetch G (k+7) q l r w
  rw [read,dispatch,taken,Option.map_some]
  rw [output_step G (k+6) _ _ _ taken,write_step G (k+4) _ _ _ taken]
  cases dir : a.move with
  | left =>
    refine ⟨l.tail,l.headD none::a.write::s,u,?_,?_⟩
    · rw [Tape.step,tail]
      rfl
    · exact congrArg (Option.map (a.emit.toList ++ ·))
        (left_step G k _ _ _ taken dir l (a.write::s) u)
  | stay =>
    refine ⟨l,a.write::s,u,?_,?_⟩
    · rw [Tape.step,tail]
      rfl
    · exact congrArg (Option.map (a.emit.toList ++ ·))
        (skip_step G k _ _ _ taken (by simp [dir]) (memory l (a.write::s) u))
  | right =>
    refine ⟨a.write::l,s,u,?_,?_⟩
    · rw [Tape.step,tail]
      rfl
    · exact congrArg (Option.map (a.emit.toList ++ ·))
        (skip_step G k _ _ _ taken (by simp [dir]) (memory (a.write::l) s u))

end OwfCommit.CircuitTM.Lower
