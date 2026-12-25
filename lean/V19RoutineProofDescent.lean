import V19RoutineProofCompare

/-! A bounded loop for computing an integer by successive reductions. -/
namespace OwfCommit.V19RoutineProofDescent

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
open V19RoutineProofJoin
open V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19StackProofSplit
open V19RoutineProofCompare
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The integer being measured is a potential. Each iteration transfers
one unit of that potential into the output counter until it reaches zero. -/
structure Rule where
  value : ℕ → ℕ → ℕ
  next : ℕ → ℕ → ℕ
  tick : ℕ → ℕ → ℕ
  invariant : ∀ m b, tick m b + value (next m b) b = value m b
  bound : ∀ m b, tick m b ≤ 1
  drops : ∀ m b, 0 < value m b → next m b < m
  shrinks : ∀ m b, next m b ≤ m

variable (D : Rule)

def restAt (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => D.next (restAt a b i) b

def answer (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => answer a b i + D.tick (restAt D a b i) b

theorem restBound (a b i : ℕ) : restAt D a b i ≤ a := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (D.shrinks _ _).trans ih

theorem answerBound (a b i : ℕ) : answer D a b i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact Nat.add_le_add ih (D.bound ..)

theorem preserved (a b i : ℕ) :
    answer D a b i + D.value (restAt D a b i) b = D.value a b := by
  induction i with
  | zero => simp [answer,restAt]
  | succ i ih => rw [answer,restAt,Nat.add_assoc,D.invariant,ih]

theorem stillActive (a b i : ℕ) (pos : 0 < D.value (restAt D a b i) b) :
    restAt D a b i + i ≤ a := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [restAt] at pos ⊢
    have prev := D.invariant (restAt D a b i) b
    have h : 0 < D.value (restAt D a b i) b := by omega
    have := ih h
    have := D.drops _ _ h
    omega

theorem done (a b : ℕ) : answer D a b a = D.value a b := by
  have inv := preserved D a b a
  by_cases pos : 0 < D.value (restAt D a b a) b
  · have le := stillActive D a b a pos
    have lt := D.drops _ _ pos
    omega
  omega

structure Implemented : Prop where
  step : ∀ {X : Type} {r a b : X → ℕ} {u : X → Word}, Fits r u →
    Computes r u (digits a) → Computes r u (digits b) →
    Computes r u (digits fun x => D.next (a x) (b x))
  count : ∀ {X : Type} {r a b : X → ℕ} {u : X → Word}, Fits r u →
    Computes r u (digits a) → Computes r u (digits b) →
    Computes r u (digits fun x => D.tick (a x) (b x))

def record (a b i : ℕ) := pack (restAt D a b i) (pack b (ones (answer D a b i)))

variable {X : Type} {r a b i : X → ℕ} {u : X → Word}

theorem nextStep (ok : Implemented D) (ha : Poly r a) (hb : Poly r b) (hi : Poly r i) :
    Computes r (fun x => record D (a x) (b x) (i x)) (fun x => record D (a x) (b x) (i x+1)) := by
  have rem : Poly r (fun x => restAt D (a x) (b x) (i x)) :=
    ha.mono fun _ => restBound ..
  have cur : Poly r (fun x => answer D (a x) (b x) (i x)) :=
    hi.mono fun _ => answerBound ..
  have rest := V19RoutineProofPair.bounded hb (fit.mpr cur)
  have entire := V19RoutineProofPair.bounded rem rest
  have A := V19RoutineProofPair.head entire
  have B := (V19RoutineProofPair.tail entire).seq (V19RoutineProofPair.head rest)
  have C := (V19RoutineProofPair.tail entire).seq (V19RoutineProofPair.tail rest)
  have advance := ok.step entire A B
  have num := plus entire C (ok.count entire A B)
  exact V19RoutineProofPair.mk entire advance (V19RoutineProofPair.mk entire B num)

theorem run (ok : Implemented D) (input : Fits r u) (A : Computes r u (digits a))
    (B : Computes r u (digits b)) :
    Computes r u (digits fun x => D.value (a x) (b x)) := by
  let state := fun (x : X) (i : ℕ) => record D (a x) (b x) i
  have base : Computes r u (fun x => state x 0) :=
    V19RoutineProofPair.mk input A (V19RoutineProofPair.mk input B (number input 0))
  have ha := size input A
  have hb := size input B
  have step : Advances r a state := by
    have first := ha.restrict (fun i : Range a => i.1)
    have second := hb.restrict (fun i : Range a => i.1)
    exact nextStep D ok first second
      (first.mono (g := fun i : Range a => i.2.val) fun i => i.2.isLt.le)
  have endState := V19RoutineProofLoop.iterate (state := state) input base A step
  have rem : Poly r (fun x => restAt D (a x) (b x) (a x)) :=
    ha.mono fun _ => restBound ..
  have cur : Poly r (fun x => answer D (a x) (b x) (a x)) :=
    ha.mono fun _ => answerBound ..
  have fields := V19RoutineProofPair.bounded hb (fit.mpr cur)
  have result := (endState.seq (V19RoutineProofPair.tail
    (V19RoutineProofPair.bounded rem fields))).seq (V19RoutineProofPair.tail fields)
  exact result.output (fun _ => congrArg ones (done D _ _))

end OwfCommit.V19RoutineProofDescent
