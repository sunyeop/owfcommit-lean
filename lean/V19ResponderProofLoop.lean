import V19ResponderProofCompose
import V19RoutineProofFold

/-! A fixed clock lets a finite controller replay every completed iteration before issuing the next word. -/
namespace OwfCommit.V19ResponderProofLoop

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len width)
open V19FlowProofPlan (Plan Bounded)
open V19ScheduleProofPlan (bytes)
open V19DecodeProofList (Commands)
open V19DecodeProofLoad (gatesOf)
open V19RoutineProofPredicate (branch natLt)
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (source room)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open V19ResponderProofData
open V19ResponderProofLocal (bind constant)

section
variable {α : Type} {d k : ℕ} (init : α) (t : ℕ) (next : ℕ → α → Plan α d k)

def loop : ℕ → Plan α d k
  | 0 => constant init
  | j+1 => bind (loop j) (j*t) (next j)

def atTick (h : List (Bits k)) (j : ℕ) := (loop init t next j).output (h.take (j*t))

@[simp] theorem start (h : List (Bits k)) : atTick init t next h 0 = init := rfl

theorem update (h : List (Bits k)) (j : ℕ) :
    atTick init t next h (j+1) =
      (next j (atTick init t next h j)).output ((h.drop (j*t)).take t) := by
  rw [atTick,loop,atTick,Nat.succ_mul]
  simp only [V19ResponderProofLocal.bind,List.take_take,min_eq_left (Nat.le_add_right (j*t) t),
    List.drop_take,Nat.add_sub_cancel_left]


theorem inside {h : List (Bits k)} {m j : ℕ} (hj : j < m) (lo : j*t ≤ h.length)
    (hi : h.length < (j+1)*t) :
    (loop init t next m).word h =
      (next j (atTick init t next h j)).word (h.drop (j*t)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [loop]
    by_cases h' : j < m
    · have early := hi.trans_le (Nat.mul_le_mul_right t h')
      simp only [V19ResponderProofLocal.bind, ite_eq_left early, ih h']
    · have eq : j=m := by omega
      subst m
      simp only [V19ResponderProofLocal.bind, ite_eq_right (Nat.not_lt.mpr lo),atTick]

theorem done (h : List (Bits k)) (j : ℕ) (eq : h.length = j*t) :
    atTick init t next h j = (loop init t next j).output h := by
  rw [atTick,← eq,List.take_length]

theorem bounded (n : ℕ) (B : ∀ j, j < n → ∀ v, Bounded (next j v) t) :
    Bounded (loop init t next n) (n*t) := by
  induction n with
  | zero => exact V19ResponderProofLocal.bounded_constant _ _
  | succ j ih =>
    rw [loop,Nat.succ_mul]
    exact V19ResponderProofLocal.bounded_bind _ _ _ (ih fun i hi => B i (by omega))
      (B j (Nat.lt_succ_self _))

end

variable {X : Type} {r n k d t : X → ℕ} {u : X → Word} {α : X → Type}
    {init : ∀ x, α x} {next : ∀ x, ℕ → α x → Plan (α x) (d x) (k x)}
    {enc : ∀ x, α x → Word}

structure Iterate (r : X → ℕ) (u : X → Word) (init : ∀ x, α x) (n t : X → ℕ)
    (next : ∀ x, ℕ → α x → Plan (α x) (d x) (k x)) (enc : ∀ x, α x → Word) : Prop where
  count : Computes r u (digits n)
  width : Computes r u (digits k)
  period : Computes r u (digits t)
  seed : Computes r u (fun x => enc x (init x))
  space : ∃ z : X → ℕ, Poly r z ∧ ∀ x j (h : List (Bits (k x))), j < n x →
    j*t x ≤ h.length → (enc x (atTick (init x) (t x) (next x) h j)).length ≤ z x
  step : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X)
    (i : Y → ℕ) (f : ∀ y, α (a y)), Access r u s v a →
    (∀ y, i y < n (a y)) → Computes s v (digits i) →
    Computes s v (fun y => enc (a y) (f y)) →
    Serves s v (fun y => next (a y) (i y) (f y)) (fun y => t (a y)) (fun y => enc (a y))

variable (L : Iterate r u init n t next enc)
include L

theorem read {Y : Type} {s m : Y → ℕ} {v : Y → Word} (a : Y → X)
    (h : ∀ y, List (Bits (k (a y)))) (A : Access r u s v a) (H : Slots s v h)
    (J : Computes s v (digits m)) (count : ∀ y, m y ≤ n (a y))
    (length : ∀ y, m y*t (a y) ≤ (h y).length) :
    Computes s v (fun y => enc (a y) (atTick (init (a y)) (t (a y)) (next (a y)) (h y) (m y))) := by
  let f := fun y j => enc (a y) (atTick (init (a y)) (t (a y)) (next (a y)) (h y) j)
  let b := fun i : Range m => i.1
  have valid (i : Range m) : i.2.val < n (a (b i)) := i.2.isLt.trans_le (count _)
  have wide (i : Range m) : (i.2.val+1)*t (a (b i)) ≤ (h (b i)).length :=
    (Nat.mul_le_mul_right _ i.2.isLt).trans (length _)
  have le (i : Range m) : i.2.val*t (a (b i)) ≤ (h (b i)).length :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (wide i)
  apply V19RoutineProofFold.fold (f := f) A.fit J (A.get L.seed)
  · obtain ⟨z,Z,B⟩ := L.space
    exact (Z.compose (a := fun i => a (b i)) (A.scale.restrict b)).mono
      (fun i => B _ _ _ (valid i) (le i))
  · intro fit U I S
    let R : Access s v (source m s) (V19RoutineProofFold.cell v m f) b :=
      ⟨fit,self _,U⟩
    let G := A.trans R
    have P := L.step _ (fun i => i.2.val)
      (fun i => atTick (init (a (b i))) (t (a (b i))) (next (a (b i))) (h (b i)) i.2.val)
      G valid I S
    have K := G.get L.width
    have T := G.get L.period
    have tail := ((H.pull R).split fit K (times fit I T) le).2
    have after (i : Range m) :
        t (a (b i)) ≤ ((h (b i)).drop (i.2.val*t (a (b i)))).length := by
      rw [List.length_drop]
      have e := wide i
      rw [Nat.succ_mul] at e
      omega
    have chunk := (tail.split fit K T after).1
    apply (P.output id _ (Access.same fit) chunk
      (fun i => (List.length_take).trans (min_eq_left (after i)))).output
    intro i
    exact congrArg (enc (a (b i))) (update _ _ _ _ _).symm


theorem serves : Serves r u (fun x => loop (init x) (t x) (next x) (n x))
    (fun x => n x*t x) enc where
  command := by
    intro Y s v a h A H lt
    let m := fun y => (h y).length / t (a y)
    have pos (y) : 0 < t (a y) := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt (lt y))
    have prior (y) : m y*t (a y) ≤ (h y).length := Nat.div_mul_le_self _ _
    have limit (y) : (h y).length < (m y+1)*t (a y) :=
      (Nat.div_lt_iff_lt_mul (pos y)).mp (Nat.lt_succ_self _)
    have idx (y) : m y < n (a y) := (Nat.div_lt_iff_lt_mul (pos y)).mpr (lt y)
    have T := A.get L.period
    have I := V19RoutineProofSum.floor A.fit H.count T
    have S := read L a h A H I (fun y => (idx y).le) prior
    have P := L.step a m (fun y => atTick (init (a y)) (t (a y)) (next (a y)) (h y) (m y))
      A idx I S
    have tail := (H.split A.fit (A.get L.width) (times A.fit I T) prior).2
    have e (y) : ((h y).drop (m y*t (a y))).length < t (a y) := by
      rw [List.length_drop]
      have hi := limit y
      rw [Nat.succ_mul] at hi
      have lo := prior y
      omega
    apply (P.command id _ (Access.same A.fit) tail e).output
    intro y
    dsimp only [id_eq]
    rw [inside _ _ _ (idx y) (prior y) (limit y)]
  output := by
    intro Y s v a h A H eq
    have B := read L a h A H (A.get L.count) (fun _ => le_rfl) (fun y => (eq y).symm.le)
    exact B.output (fun y => congrArg (enc (a y)) (done _ _ _ _ _ (eq y)))

end
end OwfCommit.V19ResponderProofLoop
