import OwfCommit.Circuits.Turing.TMReverseTape

/-!
# A finite description of the visited cells of an integer tape

The compiler back to stacks uses two lists of cells and an untouched
input suffix. It reads the current cell and its left neighbor together.
For every motion exactly two symbols are restored. A blank past the
visited region may be represented explicitly, without changing the tape.
-/
namespace OwfCommit.CircuitTMReverse.Back

/-- The left list starts immediately to the left of the head. The right
list starts at the head. Original input symbols follow that list. -/
structure Cells where
  left : List Symbol
  right : List Symbol
  raw : Word

def Cells.start (w : Word) : Cells := ⟨[],[],w⟩

def atIndex (xs : List Symbol) (n : ℕ) := xs[n]?.getD none

def view (l r : List Symbol) : Tape
  | .negSucc n => atIndex l n
  | .ofNat n => atIndex r n

def Cells.tape (x : Cells) : Tape := view x.left (x.right ++ x.raw.map some)

@[simp] theorem at_zero (xs : List Symbol) : atIndex xs 0 = xs.headD none := by
  cases xs <;> rfl

@[simp] theorem at_succ (xs : List Symbol) (n : ℕ) :
    atIndex xs (n+1) = atIndex xs.tail n := by
  cases xs <;> rfl

@[simp] theorem at_some (w : Word) (n : ℕ) : atIndex (w.map some) n = w[n]? := by
  simp [atIndex]
  cases w[n]? <;> rfl

@[simp] theorem initial (w : Word) : (Cells.start w).tape = load w := by
  funext j
  cases j with
  | negSucc n => simp [Cells.start,Cells.tape,view,load,atIndex]
  | ofNat n => simp [Cells.start,Cells.tape,view,load]

abbrev Pair := Symbol × Symbol

def Cells.seen (x : Cells) : Pair :=
  (x.left.headD none,(x.right ++ x.raw.map some).headD none)

def Cells.rest (x : Cells) : Cells :=
  ⟨x.left.tail,x.right.tail,if x.right.isEmpty then x.raw.tail else x.raw⟩

theorem remaining (x : Cells) :
    x.rest.right ++ x.rest.raw.map some = (x.right ++ x.raw.map some).tail := by
  rcases x with ⟨l,r,w⟩
  cases r <;> cases w <;> rfl

def Cells.fill (x : Cells) (left write : Symbol) : Motion → Cells
  | .left => ⟨x.left,left :: write :: x.right,x.raw⟩
  | .stay => ⟨left :: x.left,write :: x.right,x.raw⟩
  | .right => ⟨write :: left :: x.left,x.right,x.raw⟩

def Cells.after (x : Cells) (s : Symbol) (m : Motion) : Cells := x.rest.fill x.seen.1 s m

theorem pad (xs : List Symbol) (n : ℕ) :
    atIndex (xs.headD none :: xs.tail) n = atIndex xs n := by
  cases n <;> simp

theorem left_view (l r : List Symbol) (s : Symbol) :
    view l.tail (l.headD none :: s :: r.tail) = update (view l r) s .left := by
  funext j
  cases j with
  | negSucc n =>
    change atIndex l.tail n = if Int.negSucc (n+1) = 0 then s else atIndex l (n+1)
    simp
  | ofNat n =>
    rcases n with _|(_|n)
    · change l.headD none = atIndex l 0
      simp
    · rfl
    · rw [update,Motion.shift,show Int.ofNat (n+1+1) + (-1) = Int.ofNat (n+1) by simp; omega,
        ite_eq_right (by simp; omega)]
      exact (at_succ r n).symm

theorem stay_view (l r : List Symbol) (s : Symbol) :
    view (l.headD none :: l.tail) (s :: r.tail) = update (view l r) s .stay := by
  funext j
  cases j with
  | negSucc n =>
    simp only [update,Motion.shift,Int.add_zero,view,pad]
    simp
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change atIndex r.tail n = if Int.ofNat (n+1) = 0 then s else atIndex r (n+1)
      rw [ite_eq_right (by simp; omega),at_succ]

theorem right_view (l r : List Symbol) (s : Symbol) :
    view (s :: l.headD none :: l.tail) r.tail = update (view l r) s .right := by
  funext j
  cases j with
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      change atIndex (l.headD none :: l.tail) n =
        if Int.negSucc n = 0 then s else atIndex l n
      rw [ite_eq_right (by omega),pad]
  | ofNat n =>
    change atIndex r.tail n = if Int.ofNat (n+1) = 0 then s else atIndex r (n+1)
    rw [ite_eq_right (by simp; omega),at_succ]

@[simp] theorem seen_head (x : Cells) : x.seen.2 = x.tape 0 := by
  change _ = atIndex (x.right ++ x.raw.map some) 0
  exact (at_zero _).symm

@[simp] theorem rewrite_cell (x : Cells) (s : Symbol) (m : Motion) :
    (x.after s m).tape = update x.tape s m := by
  cases m <;> simp only [Cells.after,Cells.fill,Cells.seen,Cells.tape,List.cons_append,remaining,
    show x.rest.left = x.left.tail from rfl]
  · exact left_view ..
  · exact stay_view ..
  · exact right_view ..

end OwfCommit.CircuitTMReverse.Back
