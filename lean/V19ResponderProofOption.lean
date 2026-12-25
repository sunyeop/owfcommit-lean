import V19ResponderProofCompose

/-! An explicit flag separates successful classical records from terminated executions. -/
namespace OwfCommit.V19ResponderProofOption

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
open V19ResponderProofCompose (fixed)
open V19ResponderProofLocal (constant)

def encode {α : Type} (e : α → Word) : Option α → Word
  | none => [false]
  | some y => true :: e y

variable {X : Type} {r d k t : X → ℕ} {u : X → Word} {α β : X → Type}
    {e : ∀ x, α x → Word} {o : ∀ x, Option (α x)}
    {P : ∀ x, Plan (β x) (d x) (k x)} {b : ∀ x, β x → Word} {z : X → Word}

theorem present {f : ∀ x, α x} (fit : Fits r u) (T : Computes r u (fun x => e x (f x))) :
    Computes r u (fun x => encode (e x) (some (f x))) :=
  cat fit (literal fit [true]) T

theorem flag (fit : Fits r u) (T : Computes r u (fun x => encode (e x) (o x))) :
    Computes r u (fun x => [(o x).isSome]) := by
  apply (take fit T (number fit 1)).output
  intro x
  cases o x <;> rfl

theorem payload {f : ∀ x, α x} (fit : Fits r u)
    (T : Computes r u (fun x => encode (e x) (some (f x)))) :
    Computes r u (fun x => e x (f x)) :=
  drop fit T (number fit 1)

theorem byFlag (fit : Fits r u) (T : Computes r u (fun x => [(o x).isSome]))
    (yes : ∀ {Y : Type} (a : Y → X) (f : ∀ y, α (a y)), (∀ y, o (a y) = some (f y)) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y)))
    (no : ∀ {Y : Type} (a : Y → X), (∀ y, o (a y) = none) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y))) :
    Computes r u z := by
  have B : V19RoutineProofPredicate.Checks r u (fun x => (o x).isSome = true) :=
    T.output (fun _ => by simp)
  apply branch fit B
  · let a := fun i : {x // (o x).isSome = true} => i.val
    exact yes a (fun i => (o (a i)).get i.property) (fun i => (Option.some_get _).symm)
  · let a := fun i : {x // ¬ (o x).isSome = true} => i.val
    apply no a
    intro i
    have N : ¬ (o (a i)).isSome = true := i.property
    cases h : o (a i) with
    | none => rfl
    | some x => simp [h] at N

theorem byCode (fit : Fits r u) (T : Computes r u (fun x => encode (e x) (o x)))
    (yes : ∀ {Y : Type} (a : Y → X) (f : ∀ y, α (a y)), (∀ y, o (a y) = some (f y)) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => e (a y) (f y)) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y)))
    (no : ∀ {Y : Type} (a : Y → X), (∀ y, o (a y) = none) →
      Computes (fun y => r (a y)) (fun y => u (a y)) (fun y => z (a y))) :
    Computes r u z := by
  apply byFlag (o := o) fit (flag fit T) _ no
  intro Y a f H
  exact yes a f H (payload (e := fun i => e (a i)) (f := f) (fit.restrict a)
    ((T.restrict a).output (fun i => by simp only [H])))

theorem servesFlag (T : Computes r u (fun x => [(o x).isSome]))
    (yes : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (f : ∀ y, α (a y)),
      Access r u s v a → (∀ y, o (a y) = some (f y)) →
      Serves s v (fun y => P (a y)) (fun y => t (a y)) (fun y => b (a y)))
    (no : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X),
      Access r u s v a → (∀ y, o (a y) = none) →
      Serves s v (fun y => P (a y)) (fun y => t (a y)) (fun y => b (a y))) :
    Serves r u P t b where
  command := by
    intro Y s v a h A H lt
    apply byFlag (o := fun i => o (a i)) A.fit (A.get T)
    · intro Z g f eq
      exact (yes _ f (A.restrict g) eq).command id _ (Access.same (A.fit.restrict g))
        (H.restrict g) (fun i => lt (g i))
    · intro Z g eq
      exact (no _ (A.restrict g) eq).command id _ (Access.same (A.fit.restrict g))
        (H.restrict g) (fun i => lt (g i))
  output := by
    intro Y s v a h A H len
    apply byFlag (o := fun i => o (a i)) A.fit (A.get T)
    · intro Z g f eq
      exact (yes _ f (A.restrict g) eq).output id _ (Access.same (A.fit.restrict g))
        (H.restrict g) (fun i => len (g i))
    · intro Z g eq
      exact (no _ (A.restrict g) eq).output id _ (Access.same (A.fit.restrict g))
        (H.restrict g) (fun i => len (g i))

theorem serves (fit : Fits r u) (T : Computes r u (fun x => encode (e x) (o x)))
    (yes : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X) (f : ∀ y, α (a y)),
      Access r u s v a → (∀ y, o (a y) = some (f y)) →
      Computes s v (fun y => e (a y) (f y)) →
      Serves s v (fun y => P (a y)) (fun y => t (a y)) (fun y => b (a y)))
    (no : ∀ {Y : Type} {s : Y → ℕ} {v : Y → Word} (a : Y → X),
      Access r u s v a → (∀ y, o (a y) = none) →
      Serves s v (fun y => P (a y)) (fun y => t (a y)) (fun y => b (a y))) :
    Serves r u P t b := by
  apply servesFlag (o := o) (flag fit T) _ no
  intro Y s v a f A eq
  exact yes a f A eq (payload (e := fun i => e (a i)) (f := f) A.fit
    ((A.get T).output (fun i => by simp only [eq])))

theorem replace {Q : ∀ x, Plan (β x) (d x) (k x)} {m : X → ℕ}
    (A : Serves r u Q m b) (eq : ∀ x, P x = Q x) (clock : ∀ x, t x = m x) :
    Serves r u P t b := by
  rw [funext eq,funext clock]
  exact A

theorem failed {f : ∀ x, β x → Word} (fit : Fits r u) :
    Serves (d := d) (k := k) r u (fun _ => constant none) t (fun x => encode (f x)) :=
  fixed (literal fit [false])

end
end OwfCommit.V19ResponderProofOption

