import OwfCommit.Machines.WordAlgorithms.Slice

/-! Compute a dynamic list of words with a single routine. Each call sees the index and original input. -/
namespace OwfCommit.WordAlgorithmTable

open UniformWordMachine StackProgramCode StackProgramBranches StackProgramUnary
local infixr:62 " ▷ₛ " => StackProgramCode.seq
open StackProgramLower
open StackProgramRoute
open WordAlgorithmFinite WordAlgorithmGrowth
open WordAlgorithmCalc WordAlgorithmMove StackProgramCompose
open WordAlgorithmSave WordAlgorithmFlush StackProgramEmbed
open WordAlgorithmInvoke
open WordAlgorithmJoin
open WordAlgorithmSub WordAlgorithmRelease
open WordAlgorithmPair WordAlgorithmLoop
open WordAlgorithmSlice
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
  have room := WordAlgorithmPair.bounded (within p)
    (Poly.restrict input (fun i : Range n => i.1))
  obtain ⟨c,d,len⟩ := fits_of_computes h room
  have bound : Poly r (fun x => c*(r x+1)^d) := ⟨c,d,fun x => le_rfl⟩
  exact (p.mul bound).mono fun x => length_le (f x) (fun i => len ⟨x,i⟩) _

theorem advance (input : Fits r u) (p : Poly r n) (h : Given r u n f) :
    Advances r n (stage u f) := by
  let out := fun i : Range n => made (f i.1) i.2.val
  have old : Fits (fun i : Range n => r i.1) out := by
    have room := WordAlgorithmPair.bounded (within p) (Poly.restrict input (fun i : Range n => i.1))
    obtain ⟨c,d,len⟩ := fits_of_computes h room
    have bound : Poly r (fun x => c*(r x+1)^d) := ⟨c,d,fun x => le_rfl⟩
    exact ((p.mul bound).restrict (fun i : Range n => i.1)).mono
      fun i => length_le (f i.1) (fun j => len ⟨i.1,j⟩) _
  have prev := joinBound (Poly.restrict input (fun i : Range n => i.1)) old
  have all := WordAlgorithmPair.bounded (within p) prev
  have I := WordAlgorithmPair.head all
  have both := WordAlgorithmPair.tail all
  have pairParts := WordAlgorithmSlice.split prev
  have src := both.seq pairParts.1
  have pre := both.seq pairParts.2
  have value := (WordAlgorithmPair.mk all I src).seq h
  have longer := WordAlgorithmRelease.append pre value all (fits_of_computes pre all)
  have idx := plus all I (number all 1)
  have go := WordAlgorithmPair.mk all idx (join all src longer)
  apply go.output
  intro i
  simp only [pair,stage,oneMore _ i.2.isLt,out]

theorem table (input : Fits r u) (count : Computes r u (digits n)) (h : Given r u n f) :
    Computes r u (fun x => (List.finRange (n x)).flatMap (f x)) := by
  have p := size input count
  have start : Computes r u (fun x => stage u f x 0) := by
    have first := join input (identity _ u) (WordAlgorithmRelease.erase input)
    exact WordAlgorithmPair.mk input (number input 0) first
  have go := WordAlgorithmLoop.iterate (state := stage u f) input start count (advance input p h)
  have room := joinBound input (budget input p h n)
  have endFields := WordAlgorithmPair.bounded p room
  have result := (go.seq (WordAlgorithmPair.tail endFields)).seq (WordAlgorithmSlice.split room).2
  exact result.output fun _ => complete _

theorem bits (input : Fits r u) (count : Computes r u (digits n))
    {g : ∀ x, Fin (n x) → Bool} (h : Given r u n (fun x i => [g x i])) :
    Computes r u (fun x => List.ofFn (g x)) := by
  apply (table input count h).output
  intro x
  rw [List.ofFn_eq_map,List.map_eq_flatMap]

end OwfCommit.WordAlgorithmTable
