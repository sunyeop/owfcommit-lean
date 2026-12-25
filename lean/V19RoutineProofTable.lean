import V19RoutineProofSlice

/-! Compute a dynamic list of words with a single routine. Each call sees the index and original input. -/
namespace OwfCommit.V19RoutineProofTable

open V19UniformWordMachine V19StackProofCode V19StackProofBranches V19StackProofUnary
local infixr:62 " ▷ₛ " => V19StackProofCode.seq
open V19StackProofLower
open V19StackProofRoute
open V19RoutineProofFinite V19RoutineProofGrowth
open V19RoutineProofCalc V19RoutineProofMove V19StackProofCompose
open V19RoutineProofSave V19RoutineProofFlush V19StackProofEmbed
open V19RoutineProofInvoke
open V19RoutineProofJoin
open V19RoutineProofSub V19RoutineProofRelease
open V19RoutineProofPair V19RoutineProofLoop
open V19RoutineProofSlice
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def made {n : ℕ} (f : Fin n → Word) (k : ℕ) : Word :=
  ((List.finRange n).take k).flatMap f

theorem oneMore {n k : ℕ} (f : Fin n → Word) (h : k < n) :
    made f (k+1) = made f k ++ f ⟨k,h⟩ := by
  unfold made
  rw [List.take_succ_eq_append_getElem (by simpa using h),List.flatMap_append]
  simp [List.getElem_finRange]

theorem complete {n : ℕ} (f : Fin n → Word) :
    made f n = (List.finRange n).flatMap f := by
  rw [made,List.take_of_length_le (by simp)]

theorem length_le {n m : ℕ} (f : Fin n → Word) (bound : ∀ i, (f i).length ≤ m)
    (k : ℕ) : (made f k).length ≤ n*m := by
  have general (l : List (Fin n)) : (l.flatMap f).length ≤ l.length*m := by
    induction l with
    | nil => simp
    | cons i rest ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (bound i)
  apply (general _).trans
  apply Nat.mul_le_mul_right
  simp

variable {X : Type} {r n : X → ℕ} {u : X → Word}

def Given (r : X → ℕ) (u : X → Word) (n : X → ℕ) (f : ∀ x, Fin (n x) → Word) : Prop :=
  Computes (fun i : Range n => r i.1) (fun i => pack i.2.val (u i.1)) (fun i => f i.1 i.2)

def stage (u : X → Word) (f : ∀ x, Fin (n x) → Word) (x : X) (k : ℕ) :=
  pack k (joinWords (u x) (made (f x) k))

variable {f : ∀ x, Fin (n x) → Word}

theorem within (p : Poly r n) : Poly (fun i : Range n => r i.1) (fun i => i.2.val) :=
  (p.restrict (fun i : Range n => i.1)).mono fun i => i.2.isLt.le

theorem budget (input : Fits r u) (p : Poly r n) (h : Given r u n f)
    (k : X → ℕ) : Fits r (fun x => made (f x) (k x)) := by
  have room := V19RoutineProofPair.bounded (within p)
    (Poly.restrict input (fun i : Range n => i.1))
  obtain ⟨c,d,len⟩ := fits_of_computes h room
  have bound : Poly r (fun x => c*(r x+1)^d) := ⟨c,d,fun x => le_rfl⟩
  exact (p.mul bound).mono fun x => length_le (f x) (fun i => len ⟨x,i⟩) _

theorem advance (input : Fits r u) (p : Poly r n) (h : Given r u n f) :
    Advances r n (stage u f) := by
  let out := fun i : Range n => made (f i.1) i.2.val
  have old : Fits (fun i : Range n => r i.1) out := by
    have room := V19RoutineProofPair.bounded (within p) (Poly.restrict input (fun i : Range n => i.1))
    obtain ⟨c,d,len⟩ := fits_of_computes h room
    have bound : Poly r (fun x => c*(r x+1)^d) := ⟨c,d,fun x => le_rfl⟩
    exact ((p.mul bound).restrict (fun i : Range n => i.1)).mono
      fun i => length_le (f i.1) (fun j => len ⟨i.1,j⟩) _
  have prev := joinBound (Poly.restrict input (fun i : Range n => i.1)) old
  have all := V19RoutineProofPair.bounded (within p) prev
  have I := V19RoutineProofPair.head all
  have both := V19RoutineProofPair.tail all
  have pairParts := V19RoutineProofSlice.split prev
  have src := both.seq pairParts.1
  have pre := both.seq pairParts.2
  have value := (V19RoutineProofPair.mk all I src).seq h
  have longer := V19RoutineProofRelease.append pre value all (fits_of_computes pre all)
  have idx := plus all I (number all 1)
  have go := V19RoutineProofPair.mk all idx (join all src longer)
  apply go.output
  intro i
  simp only [pair,stage,oneMore _ i.2.isLt,out]

theorem table (input : Fits r u) (count : Computes r u (digits n)) (h : Given r u n f) :
    Computes r u (fun x => (List.finRange (n x)).flatMap (f x)) := by
  have p := size input count
  have start : Computes r u (fun x => stage u f x 0) := by
    have first := join input (identity _ u) (V19RoutineProofRelease.erase input)
    exact V19RoutineProofPair.mk input (number input 0) first
  have go := V19RoutineProofLoop.iterate (state := stage u f) input start count (advance input p h)
  have room := joinBound input (budget input p h n)
  have endFields := V19RoutineProofPair.bounded p room
  have result := (go.seq (V19RoutineProofPair.tail endFields)).seq (V19RoutineProofSlice.split room).2
  exact result.output fun _ => complete _

theorem bits (input : Fits r u) (count : Computes r u (digits n))
    {g : ∀ x, Fin (n x) → Bool} (h : Given r u n (fun x i => [g x i])) :
    Computes r u (fun x => List.ofFn (g x)) := by
  apply (table input count h).output
  intro x
  rw [List.ofFn_eq_map,List.map_eq_flatMap]

end OwfCommit.V19RoutineProofTable
